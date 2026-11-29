import ProSto.Poisson.SourcePpsLongTimeEstimation

/-!
# Repair: `N_n` is a sum of `n` i.i.d. `Poi(λ)` (ch-poisson.tex 984–990)

Under `N_0 = 0`, a.s. monotone paths and property (ii), for every `n` the unit
increments `(N_{k+1}-N_k)_{k<n}` are mutually independent (`iIndepFun`), each of
law `Poi(λ)`, and `N_n = ∑_{k<n} (N_{k+1}-N_k)` almost surely.
-/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace ProSto.Poisson

theorem source_pps_lgn_tlc_proof_iid_unit_increments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) (n : ℕ) :
    iIndepFun (fun (k : Fin n) ω => N ω ((k : ℕ) + 1 : ℝ) - N ω (k : ℕ)) P ∧
    iIndepFun (fun (k : Fin n) ω => (N ω ((k : ℕ) + 1 : ℝ) : ℝ) - N ω (k : ℕ)) P ∧
    (∀ k : Fin n, HasLaw (fun ω => N ω ((k : ℕ) + 1 : ℝ) - N ω (k : ℕ))
      (poissonMeasure (Real.toNNReal rate)) P) ∧
    (∀ᵐ ω ∂P, (N ω n : ℝ) = ∑ k : Fin n, ((N ω ((k : ℕ) + 1 : ℝ) : ℝ) - N ω (k : ℕ))) := by
  let time : Fin (n + 1) → ℝ := fun l => (l : ℕ)
  have hfam := hII.1 n time (fun l => by positivity) (fun l => by simp [time])
  have hnat : iIndepFun (fun (k : Fin n) ω => N ω ((k : ℕ) + 1 : ℝ) - N ω (k : ℕ)) P := by
    simpa [time] using hfam
  have hcast : ∀ k : Fin n, (fun ω => (N ω ((k : ℕ) + 1 : ℝ) : ℝ) - N ω (k : ℕ)) =ᵐ[P]
      fun ω => ((N ω ((k : ℕ) + 1 : ℝ) - N ω (k : ℕ) : ℕ) : ℝ) := by
    intro k
    filter_upwards [hmono] with ω hω
    rw [Nat.cast_sub (hω _ _ (by positivity) (by linarith))]
  refine ⟨hnat, ?_, fun k => ?_, ?_⟩
  · have h : iIndepFun (fun (k : Fin n) ω => ((N ω ((k : ℕ) + 1 : ℝ) - N ω (k : ℕ) : ℕ) : ℝ)) P :=
      hnat.comp (fun _ (x : ℕ) => (x : ℝ)) (fun _ => measurable_from_nat)
    exact (iIndepFun_congr (fun k => (hcast k).symm)).mp h
  · have h := hII.2 (k : ℕ) ((k : ℕ) + 1) (by positivity) (by linarith)
    simpa using h
  · filter_upwards [hzero] with ω hω
    have := (source_pps_lgn_tlc_proof_integer_part P N rate hr hzero hmono hII).2.1 n ω
    rw [this, hω, Fin.sum_univ_eq_sum_range (fun k : ℕ => ((N ω ((k : ℝ) + 1) : ℝ) - N ω k)) n]
    simp
end ProSto.Poisson
