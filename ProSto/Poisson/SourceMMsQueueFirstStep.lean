import ProSto.Poisson.SourceImmigrationDeathClocks
import ProSto.Poisson.SourceImmigrationDeathGenerator

/-! ch-poisson.tex 2201–2220 (repair): the actual M/M/s queue with `n` clients,
`s ∈ ℕ ∪ {∞}` servers. Clients arrive at rate `λ`; the `c = min(s,n)` busy
servers have independent service clocks `V_1,…,V_c ~ Exp(μ)`, independent of
the arrival clock `A ~ Exp(λ)` (competing exponential clocks). With
`W = min(V_1,…,V_c)` and `T = min(A,W)`, the queue length `X_t`
(`n + 1_{A ≤ t} - #{k : V_k ≤ t}`, valid up to the first event `T`) satisfies
a.s. `X_t = n` on `[0,T)`, `X_T = n+1` on `{T = A}`, `X_T = n-1` on `{T = W}`;
and `T ~ Exp(λ + min(s,n)μ)`, the jump is up with probability
`λ/(λ+min(s,n)μ)`, down with probability `min(s,n)μ/(λ+min(s,n)μ)`, the
holding time being independent of the direction. These are exactly the
birth rate `λ` and death rate `min(s,n)μ` of the M/M/s generator. If
`min(s,n) = 0` (empty queue, or `s = 0`) only `A` competes: `T = A ~ Exp(λ)`. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

/-- Number of busy servers `c = min(s,n)` as a natural number. -/
def mmsBusyNat (s : ℕ∞) (n : ℕ) : ℕ := (min s (n : ℕ∞)).toNat

theorem mmsBusyNat_cast (s : ℕ∞) (n : ℕ) : (mmsBusyNat s n : ℝ) = mmsBusy s n := rfl

theorem mmsBusyNat_le (s : ℕ∞) (n : ℕ) : mmsBusyNat s n ≤ n := by
  unfold mmsBusyNat
  have h : min s (n : ℕ∞) ≤ n := min_le_right _ _
  have hne : min s (n : ℕ∞) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  have := ENat.toNat_le_toNat h (ENat.natCast_ne_top n)
  simpa using this

/-- Queue length up to the first event: `n + 1_{A ≤ t} - #{k : V_k ≤ t}`. -/
def mmsQueueCount {Ω : Type*} (n : ℕ) {c : ℕ} (A : Ω → ℝ) (V : Fin c → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  n + (if A ω ≤ t then 1 else 0) - (Finset.univ.filter (fun k => V k ω ≤ t)).card

/-- Pathwise first step of the queue (`c ≥ 1` busy servers, `c ≤ n`), on an
outcome with distinct service clocks and `A ≠ W`. -/
theorem mms_first_step_pathwise {Ω : Type*} (n : ℕ) {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n)
    (A : Ω → ℝ) (V : Fin c → Ω → ℝ) (ω : Ω)
    (hdist : ∀ k k', k ≠ k' → V k ω ≠ V k' ω) (hAW : A ω ≠ sourceImmigrationW hc V ω) :
    (∀ t, t < sourceImmigrationT hc A V ω → mmsQueueCount n A V t ω = n) ∧
    (sourceImmigrationT hc A V ω = A ω →
      mmsQueueCount n A V (sourceImmigrationT hc A V ω) ω = n + 1) ∧
    (sourceImmigrationT hc A V ω = sourceImmigrationW hc V ω →
      mmsQueueCount n A V (sourceImmigrationT hc A V ω) ω = n - 1) := by
  set W := sourceImmigrationW hc V ω
  set T := sourceImmigrationT hc A V ω
  have hWle : ∀ k, W ≤ V k ω := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hc⟩⟩)
    (fun k => V k ω)
  have hWk0 : W = V k0 ω := hk0
  have hnone : ∀ t, t < W → Finset.univ.filter (fun k => V k ω ≤ t) = ∅ := by
    intro t ht
    exact Finset.filter_false_of_mem fun k _ => not_le.2 (lt_of_lt_of_le ht (hWle k))
  refine ⟨fun t ht => ?_, fun hTA => ?_, fun hTW => ?_⟩
  · have h1 : t < A ω := lt_of_lt_of_le ht (min_le_left _ _)
    have h2 : t < W := lt_of_lt_of_le ht (min_le_right _ _)
    unfold mmsQueueCount; rw [ite_eq_right (not_le.2 h1), hnone t h2]; simp
  · have hAW' : A ω < W := lt_of_le_of_ne (by rw [← hTA]; exact min_le_right _ _) hAW
    rw [hTA]; unfold mmsQueueCount; rw [ite_eq_left le_rfl, hnone _ hAW']; simp
  · have hWA : W < A ω := lt_of_le_of_ne (by rw [← hTW]; exact min_le_left _ _) (Ne.symm hAW)
    rw [hTW]; unfold mmsQueueCount
    rw [ite_eq_right (not_le.2 hWA)]
    have hfil : Finset.univ.filter (fun k => V k ω ≤ W) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hk
        have := lt_of_le_of_ne (hWk0 ▸ hWle k) (hdist k0 k (Ne.symm hk))
        rw [← hWk0] at this; linarith
      · rintro rfl; exact hWk0.symm.le
    rw [hfil, Finset.card_singleton]; simp

/-- The actual M/M/s queue with `n` clients and `c = min(s,n) ≥ 1` busy
servers: almost surely `X_t = n` on `[0,T)`, `X_T = n+1` on `{T=A}`,
`X_T = n-1` on `{T=W}`; `T ~ Exp(λ + min(s,n)μ)`,
`P(T=A) = λ/(λ+min(s,n)μ)`, `P(T=W) = min(s,n)μ/(λ+min(s,n)μ)`, and `T` is
independent of the direction `{T = A}`. -/
theorem source_mms_queue_first_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (s : ℕ∞) (n : ℕ)
    (hc : 1 ≤ mmsBusyNat s n) (A : Ω → ℝ) (V : Fin (mmsBusyNat s n) → Ω → ℝ)
    (hAm : Measurable A) (hVm : ∀ k, Measurable (V k))
    (hA : HasLaw A (expMeasure lam) P) (hV : ∀ k, HasLaw (V k) (expMeasure mu) P)
    (hind : iIndepFun (Fin.cons A V : Fin (mmsBusyNat s n + 1) → Ω → ℝ) P) :
    (∀ᵐ ω ∂P,
      (∀ t, t < sourceImmigrationT hc A V ω → mmsQueueCount n A V t ω = n) ∧
      (sourceImmigrationT hc A V ω = A ω →
        mmsQueueCount n A V (sourceImmigrationT hc A V ω) ω = n + 1) ∧
      (sourceImmigrationT hc A V ω = sourceImmigrationW hc V ω →
        mmsQueueCount n A V (sourceImmigrationT hc A V ω) ω = n - 1)) ∧
    HasLaw (sourceImmigrationT hc A V) (expMeasure (lam + mmsBusy s n * mu)) P ∧
    P {ω | sourceImmigrationT hc A V ω = A ω} =
      ENNReal.ofReal (lam / (lam + mmsBusy s n * mu)) ∧
    P {ω | sourceImmigrationT hc A V ω = sourceImmigrationW hc V ω} =
      ENNReal.ofReal (mmsBusy s n * mu / (lam + mmsBusy s n * mu)) ∧
    IndepFun (sourceImmigrationT hc A V) (fun ω => decide (sourceImmigrationT hc A V ω = A ω)) P := by
  have hlaw := source_immigration_first_step_law P lam mu hl hm hc A V hAm hVm hA hV hind
  rw [mmsBusyNat_cast] at hlaw
  refine ⟨?_, hlaw⟩
  set U : Fin (mmsBusyNat s n + 1) → Ω → ℝ := Fin.cons A V
  set r := sourceImmigrationRates lam mu (mmsBusyNat s n)
  have hUl : ∀ i, HasLaw (U i) (expMeasure (r i)) P := by
    intro i; refine Fin.cases ?_ (fun k => ?_) i
    · simpa [U, r, sourceImmigrationRates] using hA
    · simpa [U, r, sourceImmigrationRates] using hV k
  have hUm : ∀ i, Measurable (U i) := by
    intro i; refine Fin.cases ?_ (fun k => ?_) i
    · simpa [U] using hAm
    · simpa [U] using hVm k
  have hr : ∀ i, 0 < r i := by
    intro i; refine Fin.cases ?_ (fun k => ?_) i
    · simpa [r, sourceImmigrationRates] using hl
    · simpa [r, sourceImmigrationRates] using hm
  have hdist : ∀ᵐ ω ∂P, ∀ k k' : Fin (mmsBusyNat s n), k ≠ k' → V k ω ≠ V k' ω := by
    have : ∀ k k' : Fin (mmsBusyNat s n), ∀ᵐ ω ∂P, k ≠ k' → V k ω ≠ V k' ω := by
      intro k k'
      by_cases hkk : k = k'
      · exact ae_of_all _ fun _ h => absurd hkk h
      · have h0 := finite_pair_tie_zero P r hr U hUl hUm hind
          (show k.succ ≠ k'.succ from fun h => hkk (Fin.succ_injective _ h))
        rw [measure_eq_zero_iff_ae_notMem] at h0
        filter_upwards [h0] with ω hω _
        simpa [U] using hω
    exact ae_all_iff.2 fun k => ae_all_iff.2 fun k' => this k k'
  have htie : ∀ᵐ ω ∂P, A ω ≠ sourceImmigrationW hc V ω := by
    have hsub : {ω | A ω = sourceImmigrationW hc V ω} ⊆
        ⋃ j : Fin (mmsBusyNat s n), {ω | U 0 ω = U j.succ ω} := by
      intro ω hω
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hc⟩⟩)
        (fun k => V k ω)
      simp only [mem_ofPred_eq, sourceImmigrationW] at hω
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨k, by simpa [U, hk] using hω⟩
    have h0 : P {ω | A ω = sourceImmigrationW hc V ω} = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun j =>
        finite_pair_tie_zero P r hr U hUl hUm hind (Fin.succ_ne_zero j).symm)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω using hω
  filter_upwards [hdist, htie] with ω h1 h2
  exact mms_first_step_pathwise n hc (mmsBusyNat_le s n) A V ω h1 h2

/-- No busy server (`min(s,n) = 0`): only the arrival clock competes,
`T = A ~ Exp(λ + min(s,n)μ) = Exp(λ)` and the queue jumps up with probability
`1 = λ/(λ + min(s,n)μ)`; on `[0,A)` the queue length is `n`, at `A` it is `n+1`. -/
theorem source_mms_queue_first_step_idle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam mu : ℝ) (hl : 0 < lam) (s : ℕ∞) (n : ℕ) (h0 : mmsBusyNat s n = 0)
    (A : Ω → ℝ) (hA : HasLaw A (expMeasure lam) P) :
    HasLaw A (expMeasure (lam + mmsBusy s n * mu)) P ∧
    lam / (lam + mmsBusy s n * mu) = 1 ∧
    ∀ ω, (∀ t, t < A ω → mmsQueueCount n A (Fin.elim0 : Fin 0 → Ω → ℝ) t ω = n) ∧
      mmsQueueCount n A (Fin.elim0 : Fin 0 → Ω → ℝ) (A ω) ω = n + 1 := by
  have hb : mmsBusy s n = 0 := by rw [← mmsBusyNat_cast, h0]; simp
  refine ⟨by simpa [hb] using hA, by simp [hb, hl.ne'], fun ω => ⟨fun t ht => ?_, ?_⟩⟩
  · unfold mmsQueueCount; rw [ite_eq_right (not_le.2 ht)]; simp
  · unfold mmsQueueCount; simp

end ProSto.Poisson
