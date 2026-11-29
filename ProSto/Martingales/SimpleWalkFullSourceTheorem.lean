import ProSto.Martingales.SimpleWalkSourceRepresentation
import ProSto.Martingales.SimpleWalkNaturalFiltration
import ProSto.Martingales.SimpleWalkSymmetricIncrementLaw

/-!
# Full source simple-walk martingale representation

Source: `ch-martingales.tex:martrepr`, statement and two-point proof.
The inputs are the actual walk, its zero starting point, iid symmetric
increment laws and a martingale for its actual natural filtration. Both the
history factorization and the auxiliary integrability are derived.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

/-- One predictable process represents the entire source martingale. -/
theorem simpleWalk_martingale_full_source_representation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hzero : X 0 = 0)
    (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) μ)
    (hlaw : ∀ n, HasLaw (fun ω => X (n + 1) ω - X n ω)
      simpleWalkSymmetricIncrementLaw μ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M (Filtration.natural X (fun n => (hX n).stronglyMeasurable)) μ) :
    ∃ (H : ℕ → Ω → ℝ) (c : ℝ), H 0 = 0 ∧
      (∀ n, StronglyMeasurable[
        Filtration.natural X (fun n => (hX n).stronglyMeasurable) n] (H (n + 1))) ∧
      (∀ ω, M 0 ω = c) ∧
      (∀ n, (fun ω => M n ω - M 0 ω) =ᵐ[μ]
        fun ω => ∑ k ∈ Finset.range n,
          H (k + 1) ω * (X (k + 1) ω - X k ω)) := by
  let Z : ℕ → Ω → ℝ := fun n ω => X (n + 1) ω - X n ω
  have hZ (n : ℕ) : Measurable (Z n) := (hX (n + 1)).sub (hX n)
  have hsign (n : ℕ) : ∀ᵐ ω ∂μ, Z n ω = -1 ∨ Z n ω = 1 :=
    (simpleWalk_increment_law_properties _ (hlaw n)).1
  have hmean (n : ℕ) : (∫ ω, Z n ω ∂μ) = 0 :=
    (simpleWalk_increment_law_properties _ (hlaw n)).2
  have hXe : X = simpleWalkPath Z := by
    funext n ω
    induction n with
    | zero => simpa only [simpleWalkPath_zero, Pi.zero_apply] using congrFun hzero ω
    | succ n ih =>
      have hd := congrFun (simpleWalkPath_increment Z n) ω
      change simpleWalkPath Z (n + 1) ω - simpleWalkPath Z n ω =
        X (n + 1) ω - X n ω at hd
      linarith
  have hNat : Filtration.natural X (fun n => (hX n).stronglyMeasurable) =
      simpleWalkIncrementFiltration Z hZ := by
    calc
      _ = Filtration.natural (simpleWalkPath Z)
          (fun n => (simpleWalkPath_measurable Z hZ n).stronglyMeasurable) := by
        congr 1
      _ = _ := simpleWalk_naturalFiltration_eq_incrementFiltration Z hZ
  have hm : Martingale M (simpleWalkIncrementFiltration Z hZ) μ := by
    simpa only [hNat] using hM
  obtain ⟨H, c, h0, hp, hc, hr⟩ :=
    simpleWalk_incrementFiltration_representation μ Z hZ hind hsign hmean M hm
  refine ⟨H, c, h0, ?_, hc, hr⟩
  intro n
  rw [hNat]
  exact hp n

end ProSto.Martingales
