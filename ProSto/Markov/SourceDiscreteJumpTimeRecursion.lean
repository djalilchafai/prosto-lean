import ProSto.Poisson.CtmcActualEmbeddedStopping
import ProSto.Markov.SourceClosedSetAbsorbingState

/-! Discrete jump times on the original Markov path, source lines 1116–1125. -/

open MeasureTheory ProSto.Poisson
open scoped ENNReal
namespace ProSto.Markov

variable {E Ω : Type*}

/-- Index of the nth genuine state change, with time zero as the starting index. -/
noncomputable abbrev discretePathJumpTime (w : ℕ → E) (n : ℕ) : WithTop ℕ :=
  sourceCtmcEmbeddedIndex w n

theorem discrete_jump_times_stopping [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (n : ℕ) :
    IsStoppingTime (sourceMarkovProcessFiltration S) (fun ω => discretePathJumpTime (S.trajectory ω) n) :=
  sourceCtmcEmbeddedIndex_isStoppingTime S n

/-- Strict growth up to infinity, and permanence of infinity at every subsequent index. -/
theorem discrete_jump_times_strict_and_top (w : ℕ → E) :
    (∀ n u : ℕ, discretePathJumpTime w n = ↑u → (u : WithTop ℕ) < discretePathJumpTime w (n+1)) ∧
    (∀ n j : ℕ, n ≤ j → discretePathJumpTime w n = ⊤ → discretePathJumpTime w j = ⊤) := by
  constructor
  · intro n u hu
    cases hv : discretePathJumpTime w (n+1) with
    | top => exact WithTop.coe_lt_top u
    | coe v => exact WithTop.coe_lt_coe.mpr (sourceCtmcEmbeddedIndex_strict_of_finite_next w n u v hu hv)
  · intro n j hnj hn
    exact top_le_iff.mp (hn ▸ (sourceCtmcEmbeddedIndex_monotone w hnj : discretePathJumpTime w n ≤ _))

/-- On a finite current epoch the next index is the infimum of all strictly later times
at which the path differs from its value at that epoch. The empty infimum is infinity. -/
theorem discrete_jump_times_recursion (w : ℕ → E) :
    discretePathJumpTime w 0 = 0 ∧
    (∀ n u : ℕ, discretePathJumpTime w n = ↑u →
      discretePathJumpTime w (n+1) = ⨅ k : {k : ℕ // u < k ∧ w k ≠ w u}, (k.val : WithTop ℕ)) ∧
    (∀ n, discretePathJumpTime w n = ⊤ → discretePathJumpTime w (n+1) = ⊤) := by
  refine ⟨sourceCtmcEmbeddedIndex_zero w, ?_, fun n => (discrete_jump_times_strict_and_top w).2 n (n+1) (by omega)⟩
  intro n u hu
  apply le_antisymm
  · apply le_iInf
    rintro ⟨k, hk, hne⟩
    exact le_of_not_gt (fun h => hne (sourceCtmcEmbeddedIndex_constant_before_next w n u k hu hk.le h))
  · cases hv : discretePathJumpTime w (n+1) with
    | top => exact le_top
    | coe v =>
      exact iInf_le (fun k : {k : ℕ // u < k ∧ w k ≠ w u} => (k.val : WithTop ℕ))
        ⟨v, sourceCtmcEmbeddedIndex_strict_of_finite_next w n u v hu hv,
          sourceCtmcEmbeddedIndex_next_state_ne w n u v hu hv⟩

/-- Each sample path retains its current state over the whole half-open holding interval. -/
theorem discrete_jump_times_constant (w : ℕ → E) (n u m : ℕ)
    (hu : discretePathJumpTime w n = ↑u) (hum : u ≤ m) (hm : (m : WithTop ℕ) < discretePathJumpTime w (n+1)) :
    w m = w u :=
  sourceCtmcEmbeddedIndex_constant_before_next w n u m hu hum hm

/-- Almost surely, entering a diagonal-one state at time t freezes the path and makes
every jump with ordinal greater than t infinite. The same event works for every t. -/
theorem discrete_jump_times_absorbing_ae [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure, ∀ t, S.transition (S.trajectory ω t) (S.trajectory ω t) = 1 →
      (∀ j, S.trajectory ω (t+j) = S.trajectory ω t) ∧
      ∀ n, t < n → discretePathJumpTime (S.trajectory ω) n = ⊤ := by
  classical
  have hall : ∀ᵐ ω ∂S.measure, ∀ x : E, S.transition x x = 1 →
      ∀ t j, S.trajectory ω t = x → S.trajectory ω (t+j) = x := by
    apply ae_all_iff.mpr
    intro x
    by_cases hx : S.transition x x = 1
    · filter_upwards [(source_closedSet_and_absorbingState_paths S).2 x hx] with ω h using fun _ => h
    · exact Filter.Eventually.of_forall (fun _ h => (hx h).elim)
  filter_upwards [hall] with ω h t ht
  have stay := fun j => h _ ht t j rfl
  refine ⟨stay, ?_⟩
  intro n hn
  have bound (m : ℕ) : sourceCtmcChangeCount (S.trajectory ω) m ≤ t := by
    by_cases hm : m ≤ t
    · exact (sourceCtmcChangeCount_le _ m).trans hm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hm))
    rw [sourceCtmcChangeCount_add, (sourceCtmcChangeCount_zero_iff (fun k => S.trajectory ω (t+k)) j).2
      (fun k _ => (stay (k+1)).trans (stay k).symm), Nat.add_zero]
    exact sourceCtmcChangeCount_le _ t
  cases hv : discretePathJumpTime (S.trajectory ω) n with
  | top => rfl
  | coe v =>
    have hc := (sourceCtmcEmbeddedIndex_spec _ n v hv).1.trans (bound v)
    exact (hn.not_ge hc).elim

end ProSto.Markov
