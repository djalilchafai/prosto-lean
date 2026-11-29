import ProSto.Basics.StableLevyCompoundFinitePrefixInputLaws

/-! The actual finite arrival/mark vectors are continuous functions of
finite wait/mark prefixes, with the source partial-sum indexing retained. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyCompoundPrefixParameterMap (k : ℕ) (T : ℝ≥0)
    (q : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j => (∑ i : Fin k,if i ≤ j then q.1 i else 0)/(T : ℝ),q.2)

theorem stableLevyCompoundPrefixParameterMap_continuous (k : ℕ) (T : ℝ≥0) :
    Continuous (stableLevyCompoundPrefixParameterMap k T) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i hi
    split_ifs <;> fun_prop
  · exact continuous_snd

theorem stableLevyCompoundPrefixParameterMap_eq (k : ℕ) (T : ℝ≥0) (ω : StableLevyCompoundPathSample) :
    stableLevyCompoundPrefixParameterMap k T (stableLevyCompoundFiniteWaitMarkPrefix k ω) =
      stableLevyCompoundFinitePrefixParameters k T ω := by
  apply Prod.ext
  · funext j
    change ((∑ i : Fin k,if i ≤ j then ω.1.val i.val else 0)/(T : ℝ)) = sourcePoissonArrival ω.1.val (j.val+1)/(T : ℝ)
    congr 1
    change (∑ i : Fin k,if i ≤ j then ω.1.val i.val else 0) = sourcePoissonArrival ω.1.val (j.val+1)
    change _ = ∑ i ∈ Finset.range (j.val+1),ω.1.val i
    have he : (∑ i : Fin k,if i ≤ j then ω.1.val i.val else 0) =
        ∑ i : Fin k,if i.val < j.val+1 then ω.1.val i.val else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh : i ≤ j ↔ i.val < j.val+1 := Nat.lt_succ_iff.symm
      simp only [hh]
    rw [he,Fin.sum_univ_eq_sum_range (fun i => if i < j.val+1 then ω.1.val i else 0),← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => h.2,fun h => ⟨h.trans_le j.isLt,h⟩⟩
  · rfl

end ProSto.Basics
