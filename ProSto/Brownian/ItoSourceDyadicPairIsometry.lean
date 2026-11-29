import ProSto.Brownian.ItoSourceDyadicL2Isometry

/-! Any two finite dyadic elementary representatives have stochastic
integrals at exactly the same L2 distance as their actual integrands.
Different meshes are handled by derived nested common refinement. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSource_eLpNorm_sub_symm {A : Type*} [MeasurableSpace A]
    (f g : A → ℝ) (p : ℝ≥0∞) (μ : Measure A) :
    eLpNorm (fun x => f x-g x) p μ=eLpNorm (fun x => g x-f x) p μ := by
  convert eLpNorm_sub_comm f g p μ using 1

theorem itoSourceDyadic_pair_L2_isometry
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (T : ℝ≥0) (m n : ℕ) (U V : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (itoSourceDyadicGrid T m i)] (U i))
    (hV : ∀ i, Measurable[F (itoSourceDyadicGrid T n i)] (V i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (hV2 : ∀ i, MemLp (V i) 2 P) :
    eLpNorm (fun ω =>
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T m) U (2^m) ω-
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T n) V (2^n) ω) 2 P =
    eLpNorm (fun p : ℝ × Ω =>
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T n) V (2^n) p.1 p.2) 2
        (itoSourceTimeProbability P T) := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact itoSourceDyadic_nested_L2_isometry hB j T m k U V hU hV hU2 hV2
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hh := itoSourceDyadic_nested_L2_isometry hB j T n k V U hV hU hV2 hU2
    rw [itoSource_eLpNorm_sub_symm,itoSource_eLpNorm_sub_symm
      (fun p : ℝ × Ω => itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (n+k)) U (2^(n+k)) p.1 p.2)]
    exact hh

end
end ProSto.Brownian
