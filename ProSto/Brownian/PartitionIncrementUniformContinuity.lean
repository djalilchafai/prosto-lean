import Mathlib

/-!
# Uniform continuity controls the increments on fine partitions

Source: `ch-brownien.tex`, proof of `bmvar` (ii), lines 552–561. The source
uses Heine's theorem on the compact interval `[u,v]`: continuity of a path
there implies uniform continuity, and therefore the largest increment on a
partition tends to zero when its mesh tends to zero.

This deterministic lemma proves only the vanishing of the largest increment.
It does not prove the almost-sure continuity step for Brownian paths or the
conclusion that their total variation is infinite.
-/

open Set Filter Topology

namespace ProSto.Brownian

/-- Largest absolute increment of a function along the indicated finite
partition. The positive step-count hypothesis ensures that the finite
supremum is taken over a nonempty set. -/
def maxPartitionIncrement (f : ℝ → ℝ) (left right : ℕ → ℕ → ℝ)
    (numSteps : ℕ → ℕ) (hSteps : ∀ k, 0 < numSteps k) (k : ℕ) : ℝ :=
  (Finset.range (numSteps k)).sup'
    ⟨0, Finset.mem_range.mpr (hSteps k)⟩
    (fun i => |f (right k i) - f (left k i)|)

/-- On a compact interval, continuity and mesh convergence force the largest
absolute partition increment to tend to zero. This is the Heine-uniform-
continuity step in the proof of `bmvar` (ii). -/
theorem maxPartitionIncrement_tendsto_zero_of_continuousOn_Icc
    {u v : ℝ} (_huv : u ≤ v) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc u v))
    (left right : ℕ → ℕ → ℝ) (numSteps : ℕ → ℕ)
    (hSteps : ∀ k, 0 < numSteps k)
    (mesh : ℕ → ℝ) (hMesh : Tendsto mesh atTop (𝓝 0))
    (hLeft : ∀ k i, i < numSteps k → left k i ∈ Icc u v)
    (hRight : ∀ k i, i < numSteps k → right k i ∈ Icc u v)
    (hOrdered : ∀ k i, i < numSteps k → left k i ≤ right k i)
    (hStepBound : ∀ k i, i < numSteps k → right k i - left k i ≤ mesh k) :
    Tendsto (fun k => maxPartitionIncrement f left right numSteps hSteps k)
      atTop (𝓝 0) := by
  have hUniform : UniformContinuousOn f (Icc u v) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hNonneg : ∀ k,
      0 ≤ maxPartitionIncrement f left right numSteps hSteps k := by
    intro k
    have hmem : 0 ∈ Finset.range (numSteps k) :=
      Finset.mem_range.mpr (hSteps k)
    have hle := Finset.le_sup' (fun i => |f (right k i) - f (left k i)|) hmem
    exact (abs_nonneg _).trans (by simpa [maxPartitionIncrement] using hle)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_atTop.2 ⟨0, fun k _ => hNonneg k⟩] with k hk
    exact lt_of_lt_of_le ha hk
  · intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      (Metric.uniformContinuousOn_iff.mp hUniform) (ε / 2) (half_pos hε)
    have hMeshSmall : ∀ᶠ k in atTop, mesh k < δ := by
      exact hMesh.eventually (Iio_mem_nhds hδpos)
    filter_upwards [hMeshSmall] with k hk
    have hEach : ∀ i ∈ Finset.range (numSteps k),
        |f (right k i) - f (left k i)| < ε / 2 := by
      intro i hi
      have hi' : i < numSteps k := Finset.mem_range.mp hi
      have hdist : dist (left k i) (right k i) < δ := by
        rw [Real.dist_eq]
        rw [abs_sub_comm]
        rw [abs_of_nonneg (sub_nonneg.mpr (hOrdered k i hi'))]
        exact lt_of_le_of_lt (hStepBound k i hi') hk
      have hfdelta := hδ (left k i) (hLeft k i hi')
        (right k i) (hRight k i hi') hdist
      have hfdist : dist (f (right k i)) (f (left k i)) < ε / 2 := by
        simpa [dist_comm] using hfdelta
      simpa [Real.dist_eq] using hfdist
    have hmax : maxPartitionIncrement f left right numSteps hSteps k ≤ ε / 2 := by
      apply Finset.sup'_le
      intro i hi
      exact (hEach i hi).le
    exact lt_of_le_of_lt hmax (half_lt_self hε)

end ProSto.Brownian
