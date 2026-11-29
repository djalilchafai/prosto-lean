import ProSto.Brownian.WienerIntegralFullSourceTheorem
import ProSto.Brownian.SourcePositiveEndpointSupremum

/-! A precise topological reading of the informal remark about non-Gaussian
L² variables on a Brownian probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

attribute [local instance] Lp.simpleFunc.smul

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma gaussian_simple_constant (q : Lp.simpleFunc ℝ 2 P)
    (hg : HasGaussianLaw (fun ω => (q.val) ω) P) :
    ∃ c : ℝ, (fun ω => q.val ω) =ᵐ[P] fun _ => c := by
  let f := Lp.simpleFunc.toSimpleFunc q
  have hrep : f =ᵐ[P] (fun ω => q.val ω) := Lp.simpleFunc.toSimpleFunc_eq_toFun q
  have hf := hg.congr hrep.symm
  let m := ∫ ω, f ω ∂P
  let v := (Var[(fun ω => f ω); P]).toNNReal
  have hl : HasLaw f (gaussianReal m v) P := ⟨hf.aemeasurable, hf.map_eq_gaussianReal⟩
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var] at hl
    exact ⟨m, hrep.symm.trans hl.ae_eq_of_dirac⟩
  · let := nullSingletonClass_gaussianReal (μ := m) hv
    have hnull := f.finite_range.countable.measure_zero (gaussianReal m v)
    have he := congrArg (fun μ : Measure ℝ => μ (Set.range f)) hl.map_eq
    rw [Measure.map_apply f.measurable f.finite_range.measurableSet, Set.preimage_range, measure_univ, hnull] at he
    exact (one_ne_zero he).elim

private lemma exists_nonconstant_simple (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∃ Y : Lp.simpleFunc ℝ 2 P, ¬∃ c : ℝ, (fun ω => Y.val ω) =ᵐ[P] fun _ => c := by
  let Z := sourceWienerBrownianLp P B hB 1
  let S := {ω | 0 < Z ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable Z).measurable
  have hp : P S = (1/2 : ℝ≥0∞) := by
    have h : S =ᵐ[P] {ω | 0 < B 1 ω} :=
      (sourceWienerBrownianLp_ae P B hB 1).mono fun _ hω => by simp [S,Z,hω]
    exact (measure_congr h).trans (brownian_positive_endpoint_and_supremum hB 1 zero_lt_one).1
  let Y := Lp.simpleFunc.indicatorConst 2 hS (measure_ne_top P S) (1 : ℝ)
  have hy : (fun ω => Y.val ω) =ᵐ[P] S.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := hS) (hμs := measure_ne_top P S)
  refine ⟨Y, ?_⟩
  rintro ⟨c,hc⟩
  have h := hy.symm.trans hc
  have hpos : 0 < P S := by rw [hp]; norm_num
  have hneg : 0 < P Sᶜ := by rw [prob_compl_eq_one_sub hS,hp]; norm_num
  obtain ⟨x,hx,h1⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae h)
  obtain ⟨y,hy',h0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hneg.ne' (ae_restrict_of_ae h)
  rw [indicator_of_mem hx] at h1
  rw [indicator_of_notMem hy'] at h0
  norm_num at h1 h0
  linarith

/-- The complement of the Gaussian laws is open and dense in the L² norm.
This supplies a topology-based interpretation of the word “most.” -/
theorem source_nonGaussian_open_dense (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    let A := {f : Lp ℝ 2 P | ¬ HasGaussianLaw (fun ω => f ω) P}
    IsOpen A ∧ Dense A := by
  let A := {f : Lp ℝ 2 P | ¬ HasGaussianLaw (fun ω => f ω) P}
  have hclosed : IsClosed {f : Lp ℝ 2 P | HasGaussianLaw (fun ω => f ω) P} := by
    apply IsSeqClosed.isClosed
    intro F f hF hf
    exact preBrownian_scalar_gaussian_L2_limit (fun n ω => F n ω) (fun ω => f ω)
      (fun n => (Lp.stronglyMeasurable _).measurable) (Lp.stronglyMeasurable _).measurable
      hF (Lp.memLp _) (by simpa only [Lp.edist_def] using tendsto_iff_edist_tendsto_0.mp hf)
  refine ⟨hclosed.isOpen_compl, ?_⟩
  obtain ⟨Y,hY⟩ := exists_nonconstant_simple B hB
  apply Dense.of_closure
  apply (Lp.simpleFunc.dense (E := ℝ) (μ := P) (p := 2) (by norm_num)).mono
  intro g hg
  let q : Lp.simpleFunc ℝ 2 P := ⟨g,hg⟩
  by_cases hq : HasGaussianLaw (fun ω => g ω) P
  · obtain ⟨c,hc⟩ := gaussian_simple_constant q hq
    let δ := fun n : ℕ => (1 : ℝ)/(n+1)
    let F := fun n : ℕ => g + (δ n) • Y.val
    have hl : Tendsto F atTop (𝓝 g) := by
      simpa [F, δ] using (tendsto_const_nhds (x := g)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := Y.val)))
    apply mem_closure_of_tendsto hl
    apply Eventually.of_forall
    intro n hG
    let q' : Lp.simpleFunc ℝ 2 P := q + δ n • Y
    obtain ⟨c',hc'⟩ := gaussian_simple_constant q' hG
    apply hY
    refine ⟨(c' - c)/(δ n), ?_⟩
    filter_upwards [hc, hc', Lp.coeFn_add g ((δ n) • Y.val), Lp.coeFn_smul (δ n) Y.val] with ω hqω hq'ω hsum hscale
    have he : c + δ n * Y.val ω = c' := by
      change (g + δ n • Y.val : Lp ℝ 2 P) ω = c' at hq'ω
      change g ω = c at hqω
      simp only [hsum, Pi.add_apply,hqω,hscale, Pi.smul_apply, smul_eq_mul] at hq'ω
      exact hq'ω
    apply (eq_div_iff (by dsimp [δ]; positivity : δ n ≠ 0)).mpr
    linarith [mul_comm (δ n) (Y.val ω)]
  · exact subset_closure hq

/-- In particular the closed span of the actual Brownian coordinates is
proper, and its complement contains an open dense collection of L² variables. -/
theorem source_wiener_closed_span_proper (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    sourceWienerGaussianSpan P B hB ≠ ⊤ ∧
    Dense ((sourceWienerGaussianSpan P B hB : Set (Lp ℝ 2 P))ᶜ) := by
  have hsub : {g : Lp ℝ 2 P | ¬ HasGaussianLaw (fun ω => g ω) P} ⊆
      (sourceWienerGaussianSpan P B hB : Set (Lp ℝ 2 P))ᶜ := by
    intro g hg hmem
    obtain ⟨f,hf⟩ := sourceWienerIntegralToGaussianSpan_surjective P B hB ⟨g,hmem⟩
    have he : sourceWienerIntegral P B hB f = g := congrArg Subtype.val hf
    apply hg
    simpa only [sourceWienerVariable, he] using sourceWienerVariable_gaussian P B hB f
  have hd := (source_nonGaussian_open_dense B hB).2.mono hsub
  refine ⟨?_,hd⟩
  intro h
  obtain ⟨g,hg⟩ := hd.nonempty
  exact hg (h ▸ Submodule.mem_top)

end ProSto.Brownian
