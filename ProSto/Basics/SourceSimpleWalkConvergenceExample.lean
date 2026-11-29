import ProSto.Basics.ConvergenceRelationsFull
import ProSto.Markov.SourceIntegerWalkRecurrence
import ProSto.Markov.SourceCountableRecurrentLiouville
import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Markov.PeriodReturnKernelClosure

/-! The recurrence example in ch-rappels.tex, lines 374–377. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Markov
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

private abbrev q := countableKernelPower symmetricIntegerWalkKernel

private theorem qfin (n : ℕ) (x y : ℤ) : q n x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (countableKernelPower_le_one _ symmetric_integer_walk_row_sum n x y)

private theorem diagonal_decay : Tendsto (fun n => (q n 0 0).toReal) atTop (𝓝 0) := by
  let r (k : ℕ) := (q (2*k) 0 0).toReal
  have wallis (k : ℕ) : Real.Wallis.W k * (r k ^ 2 * (2*k+1)) = 1 := by
    simp only [r,q,(symmetric_integer_walk_return_formula k).2,ENNReal.toReal_mul,
      ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat,Real.Wallis.W_eq_factorial_ratio]
    rw [show 4*k = (2*k)*2 by omega,pow_mul]
    simp only [inv_pow]
    field_simp
  have hb : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.Wallis.W k := by
    have l := Stirling.second_wallis_limit (Real.sqrt Real.pi) (by positivity)
      Stirling.tendsto_stirlingSeq_sqrt_pi
    apply (l.eventually_const_lt ?_).mono (fun _ hk => hk.le)
    rw [Real.sq_sqrt Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hr : Tendsto r atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε^2)
    filter_upwards [hb,eventually_ge_atTop N] with k hw hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
    by_contra! he
    have hp : 1 < (k:ℝ)*ε^2 := by
      have : 1/ε^2 < (k:ℝ) := hN.trans_le (by exact_mod_cast hk)
      exact (div_lt_iff₀ (by positivity)).mp this
    have bound := calc
      (k:ℝ)*ε^2 ≤ (2*k+1)*(r k)^2 := by gcongr; linarith
      _ ≤ Real.Wallis.W k * ((r k)^2*(2*k+1)) := by
        conv_lhs => rw [mul_comm]
        exact le_mul_of_one_le_left (by positivity) hw
      _ = 1 := wallis k
    linarith
  have div2 : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨2*N,fun n hn => by omega⟩
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ (hr.comp div2)
  intro n
  change (q n 0 0).toReal ≤ r (n/2)
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with he|ho
  · exact le_of_eq (congrArg (fun k => (q k 0 0).toReal) he)
  · rw [show q n 0 0=0 from ho ▸ (symmetric_integer_walk_return_formula (n/2)).1]
    exact ENNReal.toReal_nonneg

/-- Every fixed transition atom tends to zero, including either parity. -/
theorem source_simple_walk_fixed_site_decay (x y : ℤ) :
    Tendsto (fun n => countableKernelPower symmetricIntegerWalkKernel n x y) atTop (𝓝 0) := by
  obtain ⟨l,_,hl⟩ := symmetric_integer_walk_irreducible.2 0 x
  obtain ⟨m,_,hm⟩ := symmetric_integer_walk_irreducible.2 y 0
  let c := (q l 0 x).toReal * (q m y 0).toReal
  have hc : 0<c := mul_pos (ENNReal.toReal_pos hl.ne' (qfin _ _ _)) (ENNReal.toReal_pos hm.ne' (qfin _ _ _))
  have bridge (a b : ℕ) (u v w : ℤ) : q a u v * q b v w ≤ q (a+b) u w := by
    rw [q,countableKernelPower_add]
    exact ENNReal.le_tsum (f:=fun z => q a u z * q b z w) v
  have ht : Tendsto (fun n : ℕ => l+n+m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N,fun n hn => by omega⟩
  have hd : Tendsto (fun n => (q (l+n+m) 0 0).toReal / c) atTop (𝓝 0) := by
    simpa using (diagonal_decay.comp ht).div_const c
  have hr : Tendsto (fun n => (q n x y).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hd
    intro n
    apply (le_div_iff₀ hc).mpr
    have hb := (mul_le_mul_left (bridge l n 0 x y) (q m y 0)).trans (bridge (l+n) m 0 y 0)
    have := ENNReal.toReal_mono (qfin _ _ _) hb
    simp only [ENNReal.toReal_mul] at this
    simpa only [c,mul_assoc,mul_left_comm,mul_comm] using this
  simpa only [Function.comp_def,ENNReal.ofReal_toReal (qfin _ _ _),ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr

/-- On the original walk space with any starting law, the reciprocal distance
converges in probability to zero and almost every sample has no real limit. -/
theorem source_simple_walk_reciprocal_convergence {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω ℤ) (hs : S.transition = symmetricIntegerWalkKernel) :
    let X := fun n ω => 1 / (1 + |(S.trajectory ω n : ℝ)|)
    SourceProbabilityConverges S.measure X 0 ∧
      ∀ᵐ ω ∂S.measure, ¬ ∃ z : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 z) := by
  intro X
  let := S.probability
  let μ := S.measure.map (fun ω => S.trajectory ω 0)
  have hm := sourceMarkovProcess_coordinate_measurable S 0
  have hat (x : ℤ) : μ {x} = S.initialLaw x := by
    rw [show μ {x} = S.measure {ω | S.trajectory ω 0 = x} from Measure.map_apply hm (measurableSet_singleton x), S.initial_atom]
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have atom (y : ℤ) : Tendsto (fun n => S.measure.real {ω | S.trajectory ω n = y}) atTop (𝓝 0) := by
    have lim := tendsto_lintegral_of_dominated_convergence (μ:=μ) (fun _ : ℤ => (1:ℝ≥0∞))
      (F:=fun n x => q n x y) (f:=fun _ => 0) (fun _ => measurable_of_countable _)
      (fun n => ae_of_all _ (fun x => countableKernelPower_le_one _ symmetric_integer_walk_row_sum n x y))
      (by simp) (ae_of_all _ fun x => source_simple_walk_fixed_site_decay x y)
    have integral (n : ℕ) : (∫⁻ x, q n x y ∂μ) = S.measure {ω | S.trajectory ω n=y} := by
      rw [sourceMarkovProcess_marginal,hs]
      conv_lhs => rw [← Measure.sum_smul_dirac μ]
      rw [lintegral_sum_measure]
      simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,hat,q]
    simp only [integral,lintegral_zero] at lim
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp lim
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    let F := Finset.Icc (-(N:ℤ)) (N:ℤ)
    have bound (n : ℕ) : S.measure.real {ω | ε≤|X n ω - (0:Ω → ℝ) ω|} ≤
        ∑ y ∈ F, S.measure.real {ω | S.trajectory ω n=y} := by
      refine (measureReal_mono (μ:=S.measure) (s₂:=⋃ y ∈ F, {ω | S.trajectory ω n=y}) ?_ (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le _ _)
      intro ω hw
      have pos : 0 < 1 + |(S.trajectory ω n : ℝ)| := by positivity
      have he : ε ≤ 1/(1+|(S.trajectory ω n:ℝ)|) := by
        simpa only [Set.mem_ofPred_eq,X,Pi.zero_apply,sub_zero,abs_of_nonneg (one_div_nonneg.mpr pos.le)] using hw
      have hbound := (le_div_iff₀ pos).mp he
      have hlim := (div_lt_iff₀ hε).mp hN
      have habs : |(S.trajectory ω n:ℝ)| ≤ N := by nlinarith
      obtain ⟨lo,hi⟩ := abs_le.mp habs
      have hF : S.trajectory ω n ∈ F := Finset.mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hF,rfl⟩⟩
    apply squeeze_zero (fun _ => measureReal_nonneg) bound
    simpa using tendsto_finsetSum F (fun y _ => atom y)
  · have visits := liouville_original_infinite_visits S
        ((source_chain_kernel_terminology _ symmetric_integer_walk_row_sum S hs).2.2.1.mpr
          symmetric_integer_walk_irreducible.2) (by
            intro x
            apply (sourceStateRecurrent_iff_actual_return _ _ x).mp
            generalize_proofs h
            simpa only [hs] using symmetric_integer_walk_all_recurrent x)
    filter_upwards [visits] with ω hw
    rintro ⟨z,hz⟩
    have inf (x : ℤ) : ∃ᶠ n in atTop, S.trajectory ω n=x := frequently_atTop.mpr fun N => by
      obtain ⟨n,hn,hN⟩ := (hw x).exists_gt N
      exact ⟨n,hN.le,hn⟩
    have zero : z=1 := tendsto_nhds_unique_of_frequently_eq hz tendsto_const_nhds
      ((inf 0).mono fun n hn => by simp [X,hn])
    have one : z=1/2 := tendsto_nhds_unique_of_frequently_eq hz tendsto_const_nhds
      ((inf 1).mono fun n hn => by norm_num [X,hn])
    linarith

end ProSto.Basics
