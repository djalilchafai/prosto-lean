import ProSto.Markov.SourceInvariantGeneratorEigenvector
import ProSto.Markov.SourceTwoStateTransitionMatrix

/-! All invariant measures and the normalized law for the two-state example
in the French chapter at lines 1663–1672, allowing either switch to vanish. -/
open MeasureTheory Set
open scoped ENNReal Matrix
noncomputable section
namespace ProSto.Markov

def twoStateInvariantMeasureFamily (p₀ p₁ c : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal c • (ENNReal.ofReal p₀ • Measure.dirac 1 + ENNReal.ofReal p₁ • Measure.dirac 0)

private theorem switch_atoms (p₀ p₁ c : ℝ) (hc : 0 ≤ c) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) :
    ((twoStateInvariantMeasureFamily p₀ p₁ c) {0}).toReal = c*p₁ ∧ ((twoStateInvariantMeasureFamily p₀ p₁ c) {1}).toReal = c*p₀ := by
  simp [twoStateInvariantMeasureFamily,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,ENNReal.toReal_ofReal,hc,h₀,h₁]

private theorem two_atom_total (μ : Measure (Fin 2)) : μ univ = μ {0}+μ {1} := by
  have hu : (univ : Set (Fin 2)) = {0} ∪ {1} := by ext x; fin_cases x <;> simp
  rw [hu,measure_union (by simp : Disjoint ({0} : Set (Fin 2)) {1}) (measurableSet_singleton 1)]

theorem two_state_invariant_balance (p₀ p₁ : ℝ) (h₀ : p₀ ∈ Icc 0 1) (h₁ : p₁ ∈ Icc 0 1)
    (μ : Measure (Fin 2)) (hne : μ ≠ 0) (hf : ∀ x : Fin 2, μ {x} ≠ ⊤) :
    chapterInvariantMeasure (twoStateTransitionMatrix (.ofReal p₀) (.ofReal p₁)) μ ↔
      p₀*(μ {0}).toReal = p₁*(μ {1}).toReal := by
  let K := twoStateTransitionMatrix (ENNReal.ofReal p₀) (ENNReal.ofReal p₁)
  have hp₀ : ENNReal.ofReal p₀ ≤ 1 := by simpa using (ENNReal.ofReal_le_ofReal h₀.2)
  have hp₁ : ENNReal.ofReal p₁ ≤ 1 := by simpa using (ENNReal.ofReal_le_ofReal h₁.2)
  have hr (x : Fin 2) : ∑' y, K x y = 1 := by
    rw [tsum_fintype,Fin.sum_univ_two]
    fin_cases x
    · exact tsub_add_cancel_of_le hp₀
    · exact add_tsub_cancel_of_le hp₁
  have he (x y : Fin 2) : (K x y).toReal = (!![1-p₀,p₀;p₁,1-p₁] : Matrix (Fin 2) (Fin 2) ℝ) x y := by
    fin_cases x <;> fin_cases y <;>
      simp [K,twoStateTransitionMatrix,ENNReal.toReal_sub_of_le,hp₀,hp₁,h₀.1,h₁.1]
  let v := fun x : Fin 2 => (μ {x}).toReal
  have hv : v ≠ 0 := by
    intro h
    apply hne
    apply Measure.ext_of_singleton
    intro x
    exact ((ENNReal.toReal_eq_zero_iff _).mp (congrFun h x)).resolve_right (hf x)
  change chapterInvariantMeasure K μ ↔ _
  have eqv := finite_invariant_transpose_eigenvector K hr μ hne hf
  dsimp only at eqv
  refine eqv.trans ?_
  change ((∀ x, 0 ≤ v x) ∧ Module.End.HasEigenvector _ 1 v) ↔ _
  have hp : ∀ x, 0 ≤ v x := fun _ => ENNReal.toReal_nonneg
  simp only [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,one_smul,Matrix.toLin'_apply]
  constructor
  · rintro ⟨_,hh,_⟩
    have e := congrFun hh 0
    change (∑ x, (K x 0).toReal * v x) = v 0 at e
    rw [Fin.sum_univ_two,he,he] at e
    change (1-p₀) * v 0 + p₁ * v 1 = v 0 at e
    change p₀ * v 0 = p₁ * v 1
    linarith
  · intro h
    change p₀ * v 0 = p₁ * v 1 at h
    refine ⟨hp,funext fun y => ?_,hv⟩
    change (∑ x, (K x y).toReal*v x) = v y
    rw [Fin.sum_univ_two,he,he]
    fin_cases y
    · change (1-p₀)*v 0+p₁*v 1 = v 0
      linarith
    · change p₀*v 0+(1-p₁)*v 1 = v 1
      linarith

theorem two_state_all_invariant_measures (p₀ p₁ : ℝ) (h₀ : p₀ ∈ Icc 0 1) (h₁ : p₁ ∈ Icc 0 1) :
    let K := twoStateTransitionMatrix (ENNReal.ofReal p₀) (ENNReal.ofReal p₁)
    (p₀ = 0 → p₁ = 0 → ∀ μ : Measure (Fin 2), μ ≠ 0 → (∀ x : Fin 2, μ {x} ≠ ⊤) →
      chapterInvariantMeasure K μ) ∧
    (0 < p₀+p₁ →
      (∀ μ : Measure (Fin 2), μ ≠ 0 → (∀ x : Fin 2, μ {x} ≠ ⊤) →
        (chapterInvariantMeasure K μ ↔ ∃ c : ℝ, 0 < c ∧ μ = twoStateInvariantMeasureFamily p₀ p₁ c)) ∧
      (∃! μ : Measure (Fin 2), IsProbabilityMeasure μ ∧ chapterInvariantMeasure K μ) ∧
      IsProbabilityMeasure (twoStateInvariantMeasureFamily p₀ p₁ (1/(p₀+p₁))) ∧ chapterInvariantMeasure K (twoStateInvariantMeasureFamily p₀ p₁ (1/(p₀+p₁)))) := by
  intro K
  constructor
  · intro hzero hzero' μ hm hf
    apply (two_state_invariant_balance _ _ h₀ h₁ _ hm hf).2
    simp [hzero,hzero']
  intro hsum
  let d := p₀+p₁
  have atomsum (μ : Measure (Fin 2)) (hf : ∀ x : Fin 2, μ {x} ≠ ⊤) :
      (μ univ).toReal = (μ {0}).toReal + (μ {1}).toReal := by
    rw [two_atom_total,ENNReal.toReal_add (hf _) (hf _)]
  have finite (c : ℝ) (i : Fin 2) : twoStateInvariantMeasureFamily p₀ p₁ c {i} ≠ ⊤ := by
    unfold twoStateInvariantMeasureFamily
    fin_cases i <;> simp [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply] <;> exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have classify (μ : Measure (Fin 2)) (hm : μ ≠ 0) (hf : ∀ x : Fin 2, μ {x} ≠ ⊤) :
      chapterInvariantMeasure K μ ↔ ∃ c : ℝ, 0 < c ∧ μ = twoStateInvariantMeasureFamily p₀ p₁ c := by
    rw [two_state_invariant_balance _ _ h₀ h₁ μ hm hf]
    constructor
    · intro hb
      let c := (μ univ).toReal / d
      have hμ : μ univ ≠ 0 := by simpa using hm
      have ht : μ univ ≠ ⊤ := by rw [two_atom_total]; exact ENNReal.add_ne_top.mpr ⟨hf _,hf _⟩
      have hc : 0 < c := div_pos (ENNReal.toReal_pos hμ ht) hsum
      refine ⟨c,hc,Measure.ext_of_singleton fun i => ?_⟩
      apply (ENNReal.toReal_eq_toReal_iff' (hf i) (finite c i)).mp
      obtain ⟨ha,ha'⟩ := switch_atoms p₀ p₁ c hc.le h₀.1 h₁.1
      fin_cases i
      · change (μ {0}).toReal = ((twoStateInvariantMeasureFamily p₀ p₁ c) {0}).toReal
        rw [ha]
        dsimp [c,d]; rw [atomsum μ hf]; field_simp; nlinarith
      · change (μ {1}).toReal = ((twoStateInvariantMeasureFamily p₀ p₁ c) {1}).toReal
        rw [ha']
        dsimp [c,d]; rw [atomsum μ hf]; field_simp; nlinarith
    · rintro ⟨c,hc,rfl⟩
      rw [(switch_atoms p₀ p₁ c hc.le h₀.1 h₁.1).1,(switch_atoms p₀ p₁ c hc.le h₀.1 h₁.1).2]
      ring
  have hm (c : ℝ) (hc : 0 ≤ c) : ((twoStateInvariantMeasureFamily p₀ p₁ c) univ).toReal = c*d := by
    rw [atomsum _ (finite c),(switch_atoms _ _ c hc h₀.1 h₁.1).1,(switch_atoms _ _ c hc h₀.1 h₁.1).2]
    dsimp [d]; ring
  let c := 1/d
  have hc : 0 < c := one_div_pos.mpr hsum
  let ν := twoStateInvariantMeasureFamily p₀ p₁ c
  have hν : IsProbabilityMeasure ν := by
    constructor
    have hnt : ν univ ≠ ⊤ := by
      rw [two_atom_total]; exact ENNReal.add_ne_top.mpr ⟨finite _ _,finite _ _⟩
    apply (ENNReal.toReal_eq_toReal_iff' hnt ENNReal.one_ne_top).mp
    rw [hm c hc.le,ENNReal.toReal_one]
    exact one_div_mul_cancel hsum.ne'
  let := hν
  have hinv := (classify ν (NeZero.ne ν) (finite c)).2 ⟨c,hc,rfl⟩
  refine ⟨classify,⟨ν,⟨hν,hinv⟩,?_⟩,hν,hinv⟩
  rintro μ ⟨hprob,hμ⟩
  let := hprob
  obtain ⟨e,he,rfl⟩ := (classify μ (NeZero.ne μ) (fun _ => measure_ne_top _ _)).1 hμ
  have h := hm e he.le
  rw [measure_univ,ENNReal.toReal_one] at h
  have hh : e=c := (eq_div_iff hsum.ne').mpr h.symm
  rw [hh]

end ProSto.Markov
