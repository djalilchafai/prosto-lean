import ProSto.Martingales.MandelbrotCascadeSecondMoments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A measurable actual cascade limit functional for exam2025:212–213,505–521.
EReal limsup is used only to define a measurable function on all paths; the
finite-second-moment theorem identifies it with the actual real limit AE. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeLimit {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) (ω : Ω) : ℝ :=
  (limsup (fun k => (mandelbrotCascadeTotalEnergy W root k ω : EReal)) atTop).toReal

theorem mandelbrotCascadeLimit_eq_of_tendsto {Ω : Type*}
    (W : List Bool → Ω → ℝ) (root : ℝ) (ω : Ω) (l : ℝ)
    (h : Tendsto (fun k => mandelbrotCascadeTotalEnergy W root k ω) atTop (𝓝 l)) :
    mandelbrotCascadeLimit W root ω = l := by
  unfold mandelbrotCascadeLimit
  rw [(EReal.tendsto_coe.mpr h).limsup_eq]
  rfl

theorem mandelbrotCascadeLimit_measurable
    {Ω : Type*} [MeasurableSpace Ω] (W : List Bool → Ω → ℝ)
    (hm : ∀ v, Measurable (W v)) (root : ℝ) :
    Measurable (mandelbrotCascadeLimit W root) := by
  have ht (k : ℕ) : Measurable (mandelbrotCascadeTotalEnergy W root k) :=
    (mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
      ((mandelbrotCascadeFiltration W hm).le k) le_rfl
  exact (Measurable.limsup (fun k => (ht k).coe_real_ereal)).ereal_toReal

theorem mandelbrotCascadeLimit_L2_properties
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    MemLp (mandelbrotCascadeLimit W root) 2 P ∧
    (∀ᵐ ω ∂P, Tendsto (fun k => mandelbrotCascadeTotalEnergy W root k ω) atTop
      (𝓝 (mandelbrotCascadeLimit W root ω))) ∧
    (∫ ω,mandelbrotCascadeLimit W root ω ∂P) = root := by
  obtain ⟨L,hL,hAE,h2,h1,hM⟩ := mandelbrotCascadeTotalEnergy_L2_source P W hm hi heq hmean hsecond root
  have he : mandelbrotCascadeLimit W root =ᵐ[P] L :=
    hAE.mono (fun ω hω => mandelbrotCascadeLimit_eq_of_tendsto W root ω (L ω) hω)
  refine ⟨MemLp.ae_eq he.symm hL,?_,(integral_congr_ae he).trans hM⟩
  filter_upwards [hAE,he] with ω hω hEq
  rw [hEq]
  exact hω

theorem mandelbrotCascadeSubtreeLimit_measurable_generated
    {Ω : Type*} (W : List Bool → Ω → ℝ) (root : ℝ) (b : Bool)
    (S : Set (List Bool)) (hS : ∀ v, v ≠ [] → b::v ∈ S) :
    Measurable[mandelbrotCascadeGeneratedSigma W S]
      (mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W b) root) := by
  exact (Measurable.limsup (fun k =>
    (mandelbrotCascadeSubtreeTotal_measurable_generated W root k b S hS).coe_real_ereal)).ereal_toReal

theorem mandelbrotCascadeSubtreeLimit_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hi : iIndepFun W P)
    (heq : ∀ v w, v ≠ [] → w ≠ [] → IdentDistrib (W v) (W w) P P)
    (root : ℝ) (b : Bool) :
    IdentDistrib (mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W b) root)
      (mandelbrotCascadeLimit W root) P P := by
  have hvec : IdentDistrib
      (fun ω (v : MandelbrotCascadeNonemptyWord) => W (b::v.val) ω)
      (fun ω (v : MandelbrotCascadeNonemptyWord) => W v.val ω) P P := by
    apply IdentDistrib.pi
    · intro v
      exact heq _ _ (by simp) v.property
    · exact hi.precomp (g := fun v : MandelbrotCascadeNonemptyWord => b::v.val) (by
        intro v w h
        exact Subtype.ext (List.cons.inj h).2)
    · exact hi.precomp Subtype.val_injective
  let G := fun k (u : MandelbrotCascadeNonemptyWord → ℝ) =>
    (∑ a : mandelbrotCascadeLevel k, root/(2:ℝ)^k *
      ∏ j : Fin k, u ⟨mandelbrotCascadePrefix a j,mandelbrotCascadePrefix_ne_nil a j⟩ : ℝ)
  let F := fun u : MandelbrotCascadeNonemptyWord → ℝ =>
    (limsup (fun k => (G k u : EReal)) atTop).toReal
  have hmF : Measurable F := by
    apply Measurable.ereal_toReal
    apply Measurable.limsup
    intro k
    apply Measurable.coe_real_ereal
    fun_prop
  exact hvec.comp hmF

theorem mandelbrotCascadeSubtreeLimits_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) (b c : Bool) (hbc : b ≠ c) :
    IndepFun (mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W b) root)
      (mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W c) root) P := by
  let S := fun b : Bool => {v : List Bool | ∃ u, u ≠ [] ∧ v=b::u}
  have hd : Disjoint (S b) (S c) := by
    apply disjoint_left.mpr
    rintro v ⟨u,hu,hvu⟩ ⟨w,hw,hvw⟩
    exact hbc (List.cons.inj (hvu.symm.trans hvw)).1
  apply mandelbrotCascade_independent_generated_functionals P W hm hi (S b) (S c) hd
  · exact mandelbrotCascadeSubtreeLimit_measurable_generated W root b (S b)
      (fun v hv => ⟨v,hv,rfl⟩)
  · exact mandelbrotCascadeSubtreeLimit_measurable_generated W root c (S c)
      (fun v hv => ⟨v,hv,rfl⟩)

theorem mandelbrotCascadeSubtreeLimits_independent_top_weights
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) :
    IndepFun (fun ω =>
      (mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W false) root ω,
       mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W true) root ω))
      (fun ω => (W [false] ω,W [true] ω)) P := by
  let D : Set (List Bool) := {v | 2 ≤ v.length}
  let R : Set (List Bool) := {[false],[true]}
  have hd : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv hr
    rcases hr with hr | hr
    · subst v; simp [D] at hv
    · subst v; simp [D] at hv
  have hS (b : Bool) (v : List Bool) (hv : v ≠ []) : b::v ∈ D := by
    change 2 ≤ (b::v).length
    simp only [List.length_cons]
    cases v with
    | nil => exact (hv rfl).elim
    | cons c cs => simp only [List.length_cons]; omega
  have hA := mandelbrotCascadeSubtreeLimit_measurable_generated W root false D (hS false)
  have hB := mandelbrotCascadeSubtreeLimit_measurable_generated W root true D (hS true)
  have hW (b : Bool) : Measurable[mandelbrotCascadeGeneratedSigma W R] (W [b]) := by
    apply Measurable.of_comap_le
    apply le_iSup_of_le [b]
    apply le_iSup_of_le (show [b] ∈ R by cases b <;> simp [R])
    exact le_rfl
  exact mandelbrotCascade_independent_generated_functionals P W hm hi D R hd _ _
    (hA.prodMk hB) ((hW false).prodMk (hW true))

theorem mandelbrotCascadeLimit_fixed_point
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    ∀ᵐ ω ∂P, mandelbrotCascadeLimit W root ω =
      W [false] ω / 2 * mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W false) root ω +
      W [true] ω / 2 * mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W true) root ω := by
  have hO := (mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.1
  have hS (b : Bool) : (∫⁻ ω, ENNReal.ofReal
      ((mandelbrotCascadeShiftWeights W b [false] ω)^2) ∂P) < 2 := by
    have he : (∫⁻ ω, ENNReal.ofReal ((W (b::[false]) ω)^2) ∂P) =
        ∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P := by
      simpa only [Function.comp_apply] using
        ((heq (b::[false]) [false]).comp
          (show Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) by fun_prop)).lintegral_eq
    exact he ▸ hsecond
  have hconv (b : Bool) := (mandelbrotCascadeLimit_L2_properties P
    (mandelbrotCascadeShiftWeights W b) (fun v => hm (b::v))
    (mandelbrotCascadeShiftWeights_independent P W hi b)
    (fun v w => heq (b::v) (b::w)) (fun v => hmean (b::v)) (hS b) root).2.1
  filter_upwards [hO,hconv false,hconv true] with ω hω hA hB
  have hleft := hω.comp (tendsto_add_atTop_nat 1)
  have hright := (hA.const_mul (W [false] ω/2)).add (hB.const_mul (W [true] ω/2))
  have he (k : ℕ) : mandelbrotCascadeTotalEnergy W root (k+1) ω =
      W [false] ω/2*mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W false) root k ω +
      W [true] ω/2*mandelbrotCascadeTotalEnergy (mandelbrotCascadeShiftWeights W true) root k ω := by
    simpa [Fintype.univ_bool,add_comm] using mandelbrotCascadeTotalEnergy_subtree_identity W root k ω
  exact tendsto_nhds_unique hleft (hright.congr' (Filter.Eventually.of_forall fun k => (he k).symm))

theorem mandelbrotCascadeLimit_nonnegative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hW : ∀ v, 0 ≤ᵐ[P] W v) (root : ℝ) (hroot : 0 ≤ root) :
    0 ≤ᵐ[P] mandelbrotCascadeLimit W root := by
  have hconv := (mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.1
  have hn (k : ℕ) := mandelbrotCascadeTotalEnergy_nonnegative P W hW root hroot k
  filter_upwards [hconv,ae_all_iff.mpr hn] with ω hω hpos
  exact ge_of_tendsto hω (Filter.Eventually.of_forall hpos)

theorem mandelbrotCascadeLimit_strictly_positive
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0 < W [false] ω) (root : ℝ) (hroot : 0 < root) :
    ∀ᵐ ω ∂P, 0 < mandelbrotCascadeLimit W root ω := by
  let L := mandelbrotCascadeLimit W root
  let A := mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W false) root
  let B := mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W true) root
  let S := L ⁻¹' ({0}:Set ℝ)
  let SA := A ⁻¹' ({0}:Set ℝ)
  let SB := B ⁻¹' ({0}:Set ℝ)
  have hpos (v : List Bool) : ∀ᵐ ω ∂P, 0 < W v ω :=
    (heq v [false]).symm.ae_snd measurableSet_Ioi hpositive
  have hnL : 0 ≤ᵐ[P] L := mandelbrotCascadeLimit_nonnegative P W hm hi heq hmean hsecond
    (fun v => (hpos v).mono fun _ h => h.le) root hroot.le
  have hAL : IdentDistrib A L P P := mandelbrotCascadeSubtreeLimit_identDistrib P W hi
    (fun v w _ _ => heq v w) root false
  have hBL : IdentDistrib B L P P := mandelbrotCascadeSubtreeLimit_identDistrib P W hi
    (fun v w _ _ => heq v w) root true
  have hnA : 0 ≤ᵐ[P] A := hAL.symm.ae_snd measurableSet_Ici hnL
  have hnB : 0 ≤ᵐ[P] B := hBL.symm.ae_snd measurableSet_Ici hnL
  have hfp := mandelbrotCascadeLimit_fixed_point P W hm hi heq hmean hsecond root
  have hSets : S =ᵐ[P] SA ∩ SB := by
    filter_upwards [hfp,hnA,hnB,hpos [false],hpos [true]] with ω hω hA hB hF hG
    apply propext
    change L ω=0 ↔ A ω=0 ∧ B ω=0
    change L ω = W [false] ω/2*A ω + W [true] ω/2*B ω at hω
    constructor
    · intro hz
      have hf : 0 ≤ W [false] ω/2*A ω := mul_nonneg (div_nonneg hF.le (by norm_num)) hA
      have hg : 0 ≤ W [true] ω/2*B ω := mul_nonneg (div_nonneg hG.le (by norm_num)) hB
      have hf0 : W [false] ω/2*A ω=0 := by linarith
      have hg0 : W [true] ω/2*B ω=0 := by linarith
      exact ⟨(mul_eq_zero.mp hf0).resolve_left (ne_of_gt (div_pos hF (by norm_num))),
        (mul_eq_zero.mp hg0).resolve_left (ne_of_gt (div_pos hG (by norm_num)))⟩
    · rintro ⟨ha,hb⟩
      rw [hω,ha,hb]
      ring
  have hAB := mandelbrotCascadeSubtreeLimits_independent P W hm hi root false true (by decide)
  have hAprob : P SA=P S := hAL.measure_mem_eq (measurableSet_singleton (0:ℝ))
  have hBprob : P SB=P S := hBL.measure_mem_eq (measurableSet_singleton (0:ℝ))
  have hmul : P S=P S*P S := by
    calc
      _ = P (SA ∩ SB) := measure_congr hSets
      _ = P SA*P SB := hAB.measure_inter_preimage_eq_mul {0} {0}
        (measurableSet_singleton 0) (measurableSet_singleton 0)
      _ = _ := by rw [hAprob,hBprob]
  let p := (P S).toReal
  have hp : p=p*p := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul
  have hp01 : p=0 ∨ p=1 := by
    have hh : p*(p-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl h
    · right; linarith
  have hmL : Measurable L := mandelbrotCascadeLimit_measurable W hm root
  have hSm : MeasurableSet S := (measurableSet_singleton 0).preimage hmL
  have hpne : p ≠ 1 := by
    intro he
    have hSone : P S=1 := (ENNReal.toReal_eq_one_iff _).mp he
    have hzero : L =ᵐ[P] fun _ => 0 := (mem_ae_iff_prob_eq_one hSm).mpr hSone
    have hI := integral_congr_ae hzero
    simp only [integral_zero] at hI
    have hM := (mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.2
    exact hroot.ne' (hM.symm.trans hI)
  have hp0 : p=0 := hp01.resolve_right hpne
  have hSzero : P S=0 :=
    ((ENNReal.toReal_eq_zero_iff (P S)).mp hp0).resolve_right (measure_ne_top P S)
  have hnz : ∀ᵐ ω ∂P, L ω ≠ 0 := by
    apply ae_iff.mpr
    simp only [not_not]
    change P S=0
    exact hSzero
  filter_upwards [hnL,hnz] with ω hω hn
  exact lt_of_le_of_ne hω hn.symm

/-- The literal final question: the actual limit is strictly positive with
probability1, under the additional positive-weight hypothesis. -/
theorem mandelbrotCascade_positive_limit_probability_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0 < W [false] ω) (root : ℝ) (hroot : 0 < root) :
    P {ω | 0 < mandelbrotCascadeLimit W root ω} = 1 := by
  apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
    (mandelbrotCascadeLimit_measurable W hm root))).mp
  exact mandelbrotCascadeLimit_strictly_positive P W hm hi heq hmean hsecond hpositive root hroot

theorem mandelbrotCascadeLimit_L2_convergence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k - mandelbrotCascadeLimit W root) 2 P)
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k - mandelbrotCascadeLimit W root) 1 P)
      atTop (𝓝 0) := by
  obtain ⟨L,hL,hAE,h2,h1,hM⟩ := mandelbrotCascadeTotalEnergy_L2_source P W hm hi heq hmean hsecond root
  have he : L =ᵐ[P] mandelbrotCascadeLimit W root :=
    hAE.mono (fun ω hω => (mandelbrotCascadeLimit_eq_of_tendsto W root ω (L ω) hω).symm)
  have hN (p : ℝ≥0∞) (k : ℕ) : eLpNorm (mandelbrotCascadeTotalEnergy W root k-L) p P =
      eLpNorm (mandelbrotCascadeTotalEnergy W root k-mandelbrotCascadeLimit W root) p P := by
    apply eLpNorm_congr_ae
    filter_upwards [he] with ω hω
    exact congrArg (fun x : ℝ => mandelbrotCascadeTotalEnergy W root k ω-x) hω
  exact ⟨h2.congr' (Filter.Eventually.of_forall (hN 2)),h1.congr' (Filter.Eventually.of_forall (hN 1))⟩

/-- Full original-space positive-limit conclusion for the last cascade question,
with the very same measurable limit in AE, L2 and L1 convergence. -/
theorem mandelbrotCascade_positive_limit_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0 < W [false] ω) (root : ℝ) (hroot : 0 < root) :
    Measurable (mandelbrotCascadeLimit W root) ∧ MemLp (mandelbrotCascadeLimit W root) 2 P ∧
    (∀ᵐ ω ∂P, Tendsto (fun k => mandelbrotCascadeTotalEnergy W root k ω) atTop
      (𝓝 (mandelbrotCascadeLimit W root ω))) ∧
    Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k-mandelbrotCascadeLimit W root) 2 P)
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (mandelbrotCascadeTotalEnergy W root k-mandelbrotCascadeLimit W root) 1 P)
      atTop (𝓝 0) ∧
    (∫ ω,mandelbrotCascadeLimit W root ω ∂P)=root ∧
    P {ω | 0 < mandelbrotCascadeLimit W root ω}=1 := by
  have h := mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root
  have hc := mandelbrotCascadeLimit_L2_convergence P W hm hi heq hmean hsecond root
  exact ⟨mandelbrotCascadeLimit_measurable W hm root,h.1,h.2.1,hc.1,hc.2,h.2.2,
    mandelbrotCascade_positive_limit_probability_one P W hm hi heq hmean hsecond hpositive root hroot⟩

end ProSto.Martingales
