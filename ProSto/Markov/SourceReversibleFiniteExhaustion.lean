import ProSto.Markov.SourceWeightedHilbertIsometry
import ProSto.Markov.SourceReversibleFiniteWordCriterion

/-! Finite-support tests and dominated convergence on the reversible pair measure. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private lemma joint_pairings (μ : Measure E) [SFinite μ] (K : E → E → ℝ≥0∞)
    (rows : ∀ x,∑' y,K x y=1) (rev : SourceDetailedBalance (fun x => μ {x}) K)
    (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let π := sourceReversibleJointMeasure μ K rows
    let H := fun z : E × E => f z.2 * star (g z.1)
    sourceComplexL2Pairing μ (sourceComplexKernelAverage K f) g = ∫ z,H z ∂π ∧
      sourceComplexL2Pairing μ f (sourceComplexKernelAverage K g) = ∫ z,H z.swap ∂π := by
  intro π H
  have integr : Integrable H π := sourceReversibleJointMeasure_pairing_integrable μ K rows rev f g hf hg
  have swap := sourceReversibleJointMeasure_swap μ K rows rev
  constructor <;> symm
  · change (∫ z,H z ∂(μ ⊗ₘ sourceRowKernel K rows)) = _
    rw [Measure.integral_compProd integr]
    simp only [H,integral_mul_const]
    rfl
  · change (∫ z,(H ∘ Prod.swap) z ∂(μ ⊗ₘ sourceRowKernel K rows)) = _
    rw [Measure.integral_compProd (swap.integrable_comp_of_integrable integr)]
    simp only [Function.comp_def,H,Prod.swap,integral_const_mul]
    change (∫ x,f x * (∫ y,(starRingEnd ℂ) (g y) ∂sourceKernelRowMeasure K x) ∂μ) = _
    simp_rw [integral_conj]
    rfl

/-- Detailed balance gives equality for any two finitely supported functions. -/
theorem reversible_finite_support_pairing (μ : Measure E) (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (rev : SourceReversibleMeasure K μ)
    (f g : E → ℂ) (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    sourceComplexL2Pairing μ (sourceComplexKernelAverage K f) g =
      sourceComplexL2Pairing μ f (sourceComplexKernelAverage K g) := by
  classical
  let : SigmaFinite μ :=
    Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun x => (rev.1 x).lt_top
  have mem (u : E → ℂ) (hu : (Function.support u).Finite) : MemLp u 2 μ := by
    rw [(weighted_hilbert_membership_pairing _).2.1, atomicSquareEnergy,
      tsum_eq_sum (s := hu.toFinset)]
    · exact ENNReal.sum_lt_top.mpr fun x _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (rev.1 x).lt_top
    · intro x hx
      have h : u x = 0 := by simpa using hx
      simp [h]
  have pair := joint_pairings μ K rows rev.2.2 f g (mem f hf) (mem g hg)
  have swap := sourceReversibleJointMeasure_swap μ K rows rev.2.2
  exact pair.1.trans ((swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun z : E × E => f z.2 * star (g z.1))).symm.trans pair.2.symm)

/-- Both truncated complex pairings converge for every finite exhaustion. -/
theorem reversible_finite_exhaustion_pairings (μ : Measure E) (K : E → E → ℝ≥0∞)
    (rows : ∀ x,∑' y,K x y=1) (rev : SourceReversibleMeasure K μ)
    (f g : E → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (A : ℕ → Set E)
    (fin : ∀ n,(A n).Finite) (mono : Monotone A) (covers : ⋃ n,A n=univ) :
    let F := fun n => (A n).indicator f
    let G := fun n => (A n).indicator g
    let L := fun a b => sourceComplexL2Pairing μ (sourceComplexKernelAverage K a) b
    let R := fun a b => sourceComplexL2Pairing μ a (sourceComplexKernelAverage K b)
    let π := sourceReversibleJointMeasure μ K rows
    (∀ n,(Function.support (F n)).Finite ∧ (Function.support (G n)).Finite ∧ L (F n) (G n)=R (F n) (G n)) ∧
    Tendsto (fun n => L (F n) (G n)) atTop (𝓝 (L f g)) ∧
    Tendsto (fun n => R (F n) (G n)) atTop (𝓝 (R f g)) ∧ L f g=R f g ∧
    ∀ x y,π {(x,y)} = μ {x}*K x y ∧ π {(x,y)} = μ {y}*K y x := by
  intro F G L R π
  let : SigmaFinite μ := Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun x => (rev.1 x).lt_top
  let H := fun z : E × E => f z.2 * star (g z.1)
  let Hn := fun n (z : E × E) => F n z.2 * star (G n z.1)
  have integ : Integrable H π := sourceReversibleJointMeasure_pairing_integrable μ K rows rev.2.2 f g hf hg
  have swap := sourceReversibleJointMeasure_swap μ K rows rev.2.2
  have hf' (n) : MemLp (F n) 2 μ := hf.indicator (fin n).measurableSet.nullMeasurableSet
  have hg' (n) : MemLp (G n) 2 μ := hg.indicator (fin n).measurableSet.nullMeasurableSet
  have pair n := joint_pairings μ K rows rev.2.2 (F n) (G n) (hf' n) (hg' n)
  have orig := joint_pairings μ K rows rev.2.2 f g hf hg
  have eventually_mem (x : E) : ∀ᶠ n in atTop,x∈A n := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (covers ▸ (mem_univ x))
    exact (eventually_ge_atTop k).mono fun _ hn => mono hn hk
  have conv (z : E × E) : Tendsto (fun n => Hn n z) atTop (𝓝 (H z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem z.1,eventually_mem z.2] with n h₁ h₂
    simp [Hn,H,F,G,h₁,h₂]
  have bound (n) (z : E × E) : ‖Hn n z‖≤‖H z‖ := by
    by_cases h₁ : z.1∈A n <;> by_cases h₂ : z.2∈A n <;> simp [Hn,H,F,G,h₁,h₂] <;> positivity
  have left : Tendsto (fun n => ∫ z,Hn n z ∂π) atTop (𝓝 (∫ z,H z ∂π)) :=
    tendsto_integral_of_dominated_convergence _ (fun _ => (measurable_of_countable _).aestronglyMeasurable)
      integ.norm (fun n => ae_of_all _ (bound n)) (ae_of_all _ conv)
  have right : Tendsto (fun n => ∫ z,Hn n z.swap ∂π) atTop (𝓝 (∫ z,H z.swap ∂π)) :=
    tendsto_integral_of_dominated_convergence _ (fun _ => (measurable_of_countable _).aestronglyMeasurable)
      (swap.integrable_comp_of_integrable integ).norm (fun n => ae_of_all _ (fun z => bound n z.swap))
      (ae_of_all _ fun z => conv z.swap)
  have equal n : L (F n) (G n)=R (F n) (G n) := by
    exact (pair n).1.trans ((swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (Hn n)).symm.trans (pair n).2.symm)
  have l : Tendsto (fun n => L (F n) (G n)) atTop (𝓝 (L f g)) := by
    simpa only [(pair _).1,orig.1,L] using left
  have r : Tendsto (fun n => R (F n) (G n)) atTop (𝓝 (R f g)) := by
    simpa only [(pair _).2,orig.2,R] using right
  refine ⟨fun n => ⟨(fin n).subset support_indicator_subset,(fin n).subset support_indicator_subset,equal n⟩,
    l,r,tendsto_nhds_unique l (by simpa only [equal] using r),?_⟩
  intro x y
  have h := sourceReversibleJointMeasure_singleton μ K rows x y
  exact ⟨h,h.trans (rev.2.2 x y)⟩
end ProSto.Markov
