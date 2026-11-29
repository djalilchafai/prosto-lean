import Mathlib.Probability.Process.Filtration

/-! Natural filtrations of discrete processes with measurable state spaces.
At time n this is precisely the pullback of the finite observed history. -/
open MeasureTheory Set
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_discrete_filtration_iff (A : ℕ → MeasurableSpace Ω) :
    (∃ F : Filtration ℕ m, ∀ n, F n = A n) ↔ Monotone A ∧ ∀ n, A n ≤ m := by
  constructor
  · rintro ⟨F,h⟩
    constructor
    · intro i j hij
      simpa only [←h] using F.mono hij
    · intro n
      rw [←h]; exact F.le n
  · rintro ⟨hA,hle⟩
    exact ⟨⟨A,hA,hle⟩,fun _ => rfl⟩

/-- Arbitrary measurable state spaces, without a topology or completion. -/
def sourceDiscreteNaturalFiltration {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (X : (i : ℕ) → Ω → E i) (hm : ∀ i, Measurable (X i)) : Filtration ℕ m where
  seq n := ⨆ i ≤ n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ hij := biSup_mono fun _ => ge_trans hij
  le' _ := iSup₂_le fun i _ => (hm i).comap_le

theorem source_discrete_history_filtration {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (X : (i : ℕ) → Ω → E i) (hm : ∀ i, Measurable (X i)) :
    let F := sourceDiscreteNaturalFiltration X hm
    (∀ n, F n = MeasurableSpace.comap (fun ω (i : Iic n) => X i ω) inferInstance) ∧
    (∀ n (A : Set Ω), MeasurableSet[F n] A ↔
      ∃ U : Set ((i : Iic n) → E i), MeasurableSet U ∧
        (fun ω (i : Iic n) => X i ω) ⁻¹' U = A) ∧
    (∀ n, Measurable[F n] (X n)) ∧
    (∀ G : Filtration ℕ m, (∀ n, Measurable[G n] (X n)) ↔ F ≤ G) := by
  intro F
  have he (n : ℕ) : F n = MeasurableSpace.comap (fun ω (i : Iic n) => X i ω) inferInstance := by
    rw [MeasurableSpace.comap_process_pi]
    change (⨆ i ≤ n, MeasurableSpace.comap (X i) inferInstance) = _
    exact iSup_subtype'
  have hX (n : ℕ) : Measurable[F n] (X n) :=
    Measurable.of_comap_le (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl))
  refine ⟨he,fun n A => ?_,hX,?_⟩
  · rw [he]
    exact MeasurableSpace.measurableSet_comap
  · intro G
    constructor
    · intro hg n
      exact iSup₂_le fun j hj => ((hg j).mono (G.mono hj) le_rfl).comap_le
    · intro h n
      exact (hX n).mono (h n) le_rfl

end ProSto.Martingales
