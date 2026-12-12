import ProSto.Poisson.SourceImmigrationDeathClocks
import ProSto.Poisson.SourceImmigrationDeathGenerator
import ProSto.Poisson.SourceCtmcExplosiveTrajectoryLaw

/-! ch-poisson.tex 2143–2149 (file M/M/∞): «Si n=0 alors l'étude est simplifiée car seul A
est présent. Cette construction peut être renouvelée de manière indépendante après le temps T,
grâce à l'absence de mémoire des lois exponentielles. Ce modèle correspond à une chaîne de Markov
à temps continu sur E=ℕ avec temporisation donnée par λ(n)=λ+nμ et noyau de transition donné par
P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}.»

Model (`SourceMMInfClockModel`, original probability space): an initial number of atoms
`X_0`, and for each step `k` a fresh clock vector `(A, V_1, V_2, …)` with `A ∼ Exp(λ)`,
`V_i ∼ Exp(μ)`, independent coordinates, independent across steps and of `X_0` (the
renewal of the construction after `T`). The state is updated at `T = min(A, V_1, …, V_{Z_k})`:
`Z_{k+1} = Z_k + 1` on `{T = A}`, `Z_k - 1` otherwise; for `Z_k = 0` only `A` is present.

Results:
* `source_mminf_clock_zero_state`: if `Z_k = 0`, `T_k = A_k` and `Z_{k+1} = 1`;
* `source_mminf_clock_prefix_law`: the joint law of `(Z_0, T_0, …, Z_k, T_k)` is
  `P(X_0 = z_0) ∏_{j<k} P(z_j,z_{j+1}) ∏_{j≤k} Exp(λ+z_jμ)(B_j)` on prefix rectangles;
* `source_mminf_clock_seq_law`: the whole sequence `(Z_k, T_k)_k` has the same law as the
  (state, holding time) sequence `(Y_k, A(Y_k,k))_k` of ANY course construction
  `SourceCtmcRawConstruction` (embedded chain with kernel `P`, independent exponential clock
  array of rates `λ(·)` independent of the chain) with the same initial law;
* `source_mminf_clock_is_ctmc`: hence equality of the laws of the marked jump sequences
  `(Z_n, S_n)`, of the paths `X_t = Z_{N_t}` and of the paths killed at `T_∞`;
  `source_mminf_clock_is_ctmc_original`: the same for `SourceCtmcOriginalConstruction`.

Proof: competing exponential clocks (`source_immigration_first_step_law`: `T ∼ Exp(λ+nμ)`,
`P(T = A) = λ/(λ+nμ)`, `T` independent of `{T = A}`) give the one-step kernel
`P(n,·) ⊗ Exp(λ+nμ)`; independence of the step vector from the past σ-algebra gives the
product formula by induction; on the course side, independence of the chain and of the clock
array plus the Markov prefix formula give the same product; finite-dimensional laws on the
generating π-system `{ {n} × B }` and projective uniqueness give equality of the laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace ProSto.Poisson

/-- Rate of coordinate `j` of a step clock vector: `j = 0` is the arrival clock `A ∼ Exp(λ)`,
`j = i + 1` is the survival clock `V_{i+1} ∼ Exp(μ)` of the `(i+1)`-th present atom. -/
def mmcClockRate (lam mu : ℝ) (j : ℕ) : ℝ := if j = 0 then lam else mu

/-- `T = min(A, V_1, …, V_n)` for the clock vector `c` (`A = c 0`, `V_i = c i`); `T = A` if `n = 0`. -/
def mmcHold (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  if h : n = 0 then c 0 else
    sourceImmigrationT (Nat.one_le_iff_ne_zero.2 h) (fun c : ℕ → ℝ => c 0)
      (fun (i : Fin n) (c : ℕ → ℝ) => c (i.val + 1)) c

/-- `X_T = n + 1` on `{T = A}`, `X_T = n - 1` otherwise (i.e. on `{T = W}`). -/
def mmcNext (n : ℕ) (c : ℕ → ℝ) : ℕ := if mmcHold n c = c 0 then n + 1 else n - 1

theorem measurable_mmcHold (n : ℕ) : Measurable (mmcHold n) := by
  unfold mmcHold
  by_cases h : n = 0
  · simp only [h, dite_true]; exact measurable_pi_apply 0
  · simp only [h, dite_false]
    unfold sourceImmigrationT sourceImmigrationW
    refine (measurable_pi_apply 0).min ?_
    have e : (fun c : ℕ → ℝ => Finset.univ.inf' (Finset.univ_nonempty_iff.2
        ⟨⟨0, Nat.one_le_iff_ne_zero.2 h⟩⟩) (fun k : Fin n => c (k.val + 1))) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.one_le_iff_ne_zero.2 h⟩⟩)
          (fun (k : Fin n) (c : ℕ → ℝ) => c (k.val + 1)) := by
      funext c; rw [Finset.inf'_apply]
    rw [e]
    exact Finset.inf'_induction _ _ (p := Measurable) (fun f hf g hg => hf.inf hg)
      (fun k _ => measurable_pi_apply _)

theorem measurable_mmcNext_uncurry : Measurable (fun p : ℕ × (ℕ → ℝ) => mmcNext p.1 p.2) := by
  have h : Measurable (fun p : (ℕ → ℝ) × ℕ => mmcNext p.2 p.1) := by
    refine measurable_from_prod_countable_left (fun n => ?_)
    have hs : MeasurableSet {c : ℕ → ℝ | mmcHold n c = c 0} :=
      measurableSet_eq_fun (measurable_mmcHold n) (measurable_pi_apply 0)
    change Measurable (fun c : ℕ → ℝ => if mmcHold n c = c 0 then n + 1 else n - 1)
    exact Measurable.ite hs measurable_const measurable_const
  exact h.comp measurable_swap

/-- The state sequence started from `z₀` driven by the step clock vectors `g k`. -/
def mmcState (z0 : ℕ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ
  | 0 => z0
  | k + 1 => mmcNext (mmcState z0 g k) (g k)

section StepLaw
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Lines 2133–2143 for a clock vector with independent coordinates `A = c 0 ∼ Exp(λ)`,
`V_i = c i ∼ Exp(μ)`: from state `n`,
`P(X_T = m, T ∈ B) = P(n,m) · Exp(λ+nμ)(B)` (including `n = 0`, where only `A` is present). -/
theorem mmc_step_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (c : Ω → ℕ → ℝ)
    (hcm : ∀ j, Measurable (fun ω => c ω j))
    (hlaw : ∀ j, HasLaw (fun ω => c ω j) (expMeasure (mmcClockRate lam mu j)) P)
    (hind : iIndepFun (fun j ω => c ω j) P) (n m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | mmcNext n (c ω) = m ∧ mmcHold n (c ω) ∈ B} =
      immigrationDeathKernel lam mu n m * expMeasure (immigrationDeathRate lam mu n) B := by
  have hK := (source_immigrationDeath_kernel lam mu hl hm.le).2.2
  by_cases hn : n = 0
  · subst hn
    have hA := (hlaw 0).map_eq
    simp only [mmcClockRate, ite_true] at hA
    have hH : ∀ ω, mmcHold 0 (c ω) = c ω 0 := fun ω => by simp [mmcHold]
    have hN : ∀ ω, mmcNext 0 (c ω) = 1 := fun ω => by simp [mmcNext, hH]
    rw [hK.2 m]
    simp only [hN, hH, immigrationDeathRate, Nat.cast_zero, zero_mul, add_zero]
    by_cases h1 : (1 : ℕ) = m
    · subst h1
      simp only [true_and, ite_true, one_mul]
      rw [← hA, Measure.map_apply (hcm 0) hB]; rfl
    · simp [h1, Ne.symm h1]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    set A : Ω → ℝ := fun ω => c ω 0
    set V : Fin n → Ω → ℝ := fun i ω => c ω (i.val + 1)
    have hT : ∀ ω, mmcHold n (c ω) = sourceImmigrationT hn1 A V ω := fun ω => by
      simp only [mmcHold, hn, dite_false]; rfl
    have hcons : (Fin.cons A V : Fin (n + 1) → Ω → ℝ) = fun i ω => c ω i.val := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have hind' : iIndepFun (Fin.cons A V : Fin (n + 1) → Ω → ℝ) P := by
      rw [hcons]
      exact hind.precomp (g := Fin.val) Fin.val_injective
    have hAl : HasLaw A (expMeasure lam) P := by simpa [mmcClockRate] using hlaw 0
    have hVl : ∀ k, HasLaw (V k) (expMeasure mu) P := fun k => by
      simpa [mmcClockRate] using hlaw (k.val + 1)
    obtain ⟨hTlaw, hPA, -, hTind⟩ := source_immigration_first_step_law P lam mu hl hm hn1 A V
      (hcm 0) (fun k => hcm _) hAl hVl hind'
    have hTm : Measurable (sourceImmigrationT hn1 A V) := by
      have : sourceImmigrationT hn1 A V = fun ω => mmcHold n (c ω) := by funext ω; rw [hT]
      rw [this]; exact (measurable_mmcHold n).comp (measurable_pi_iff.2 hcm)
    have hTB : P {ω | sourceImmigrationT hn1 A V ω ∈ B} =
        expMeasure (lam + n * mu) B := by
      rw [← hTlaw.map_eq, Measure.map_apply hTm hB]; rfl
    have hsum : ENNReal.ofReal (lam / (lam + n * mu)) + ENNReal.ofReal (n * mu / (lam + n * mu))
        = 1 := by
      have htot : 0 < lam + n * mu := by positivity
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self htot.ne',
        ENNReal.ofReal_one]
    -- the two events of the competing clocks
    have hmul : ∀ b : Bool, P {ω | sourceImmigrationT hn1 A V ω ∈ B ∧
        decide (sourceImmigrationT hn1 A V ω = A ω) = b} =
        expMeasure (lam + n * mu) B * P {ω | decide (sourceImmigrationT hn1 A V ω = A ω) = b} := by
      intro b
      have := hTind.measure_inter_preimage_eq_mul B {b} hB (measurableSet_singleton b)
      rw [← hTB]; exact this
    have hPnot : P {ω | decide (sourceImmigrationT hn1 A V ω = A ω) = false} =
        ENNReal.ofReal (n * mu / (lam + n * mu)) := by
      have hms : MeasurableSet {ω | sourceImmigrationT hn1 A V ω = A ω} :=
        measurableSet_eq_fun hTm (hcm 0)
      have : {ω | decide (sourceImmigrationT hn1 A V ω = A ω) = false} =
          {ω | sourceImmigrationT hn1 A V ω = A ω}ᶜ := by ext ω; simp
      rw [this, prob_compl_eq_one_sub hms, hPA, ← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hPyes : P {ω | decide (sourceImmigrationT hn1 A V ω = A ω) = true} =
        ENNReal.ofReal (lam / (lam + n * mu)) := by
      rw [← hPA]; congr 1; ext ω; simp
    rw [hK.1 n m]
    simp only [immigrationDeathRate]
    by_cases hup : m = n + 1
    · subst hup
      have hne : ¬ (n + 1 + 1 = n) := by omega
      simp only [ite_true, hne, ite_false, add_zero]
      have : {ω | mmcNext n (c ω) = n + 1 ∧ mmcHold n (c ω) ∈ B} =
          {ω | sourceImmigrationT hn1 A V ω ∈ B ∧
            decide (sourceImmigrationT hn1 A V ω = A ω) = true} := by
        ext ω
        simp only [mem_ofPred_eq, mmcNext, hT, decide_eq_true_eq]
        by_cases h : sourceImmigrationT hn1 A V ω = A ω
        · simp [h, A]
        · have : ¬ sourceImmigrationT hn1 A V ω = c ω 0 := h
          simp only [this, ite_false]
          constructor
          · rintro ⟨h1, -⟩; omega
          · rintro ⟨-, h2⟩; exact absurd h2 h
      rw [this, hmul, hPyes, mul_comm]
    · by_cases hdown : m + 1 = n
      · subst hdown
        simp only [hup, ite_false, zero_add, ite_true]
        have : {ω | mmcNext (m + 1) (c ω) = m ∧ mmcHold (m + 1) (c ω) ∈ B} =
            {ω | sourceImmigrationT hn1 A V ω ∈ B ∧
              decide (sourceImmigrationT hn1 A V ω = A ω) = false} := by
          ext ω
          simp only [mem_ofPred_eq, mmcNext, hT, decide_eq_false_iff_not]
          by_cases h : sourceImmigrationT hn1 A V ω = A ω
          · have : sourceImmigrationT hn1 A V ω = c ω 0 := h
            simp only [this, ite_true]
            constructor
            · rintro ⟨h1, -⟩; omega
            · rintro ⟨-, h2⟩; exact absurd rfl h2
          · have : ¬ sourceImmigrationT hn1 A V ω = c ω 0 := h
            simp [this, h]
        rw [this, hmul, hPnot, mul_comm]
      · simp only [hup, hdown, ite_false, add_zero, zero_mul]
        have : {ω | mmcNext n (c ω) = m ∧ mmcHold n (c ω) ∈ B} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mmcNext, mem_empty_iff_false, iff_false, not_and]
          intro h; split_ifs at h <;> omega
        rw [this, measure_empty]

/-- The holding time from state `n` has law `Exp(λ + nμ)`. -/
theorem mmc_hold_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (c : Ω → ℕ → ℝ)
    (hcm : ∀ j, Measurable (fun ω => c ω j))
    (hlaw : ∀ j, HasLaw (fun ω => c ω j) (expMeasure (mmcClockRate lam mu j)) P)
    (hind : iIndepFun (fun j ω => c ω j) P) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | mmcHold n (c ω) ∈ B} = expMeasure (immigrationDeathRate lam mu n) B := by
  have hc : Measurable c := measurable_pi_iff.2 hcm
  have hNm : Measurable (fun ω => mmcNext n (c ω)) :=
    measurable_mmcNext_uncurry.comp (measurable_const.prodMk hc)
  have hHm : Measurable (fun ω => mmcHold n (c ω)) := (measurable_mmcHold n).comp hc
  have hU : {ω | mmcHold n (c ω) ∈ B} = ⋃ m, {ω | mmcNext n (c ω) = m ∧ mmcHold n (c ω) ∈ B} := by
    ext ω; simp
  rw [hU, measure_iUnion]
  · simp_rw [mmc_step_law P lam mu hl hm c hcm hlaw hind n _ hB]
    rw [ENNReal.tsum_mul_right, (source_immigrationDeath_kernel lam mu hl hm.le).2.1 n, one_mul]
  · intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    exact h1.1.symm.trans h2.1
  · intro m
    exact (measurableSet_singleton m |>.preimage hNm).inter (hB.preimage hHm)

end StepLaw

/-! ### The chain driven by independent step clock vectors -/

section Chain
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `D_k`: started at `z 0`, the chain driven by `G` visits `z 0, …, z k` and the first `k`
holding times lie in `B 0, …, B (k-1)`. -/
def mmcPrefixEvent (G : ℕ → Ω → ℕ → ℝ) (z : ℕ → ℕ) (B : ℕ → Set ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j ≤ k, mmcState (z 0) (fun i => G i ω) j = z j) ∧ ∀ j < k, mmcHold (z j) (G j ω) ∈ B j}

/-- The past σ-algebra `σ(G_0, …, G_{k-1})`. -/
def mmcPast (G : ℕ → Ω → ℕ → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Set.Iio k, MeasurableSpace.comap (G i) MeasurableSpace.pi

theorem mmcPast_measurable_G (G : ℕ → Ω → ℕ → ℝ) {i k : ℕ} (hik : i < k) :
    Measurable[mmcPast G k] (G i) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio k) =>
    MeasurableSpace.comap (G i) MeasurableSpace.pi) i hik)

theorem mmcPast_measurable_state (G : ℕ → Ω → ℕ → ℝ) (z0 : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[mmcPast G k] (fun ω => mmcState z0 (fun i => G i ω) j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact measurable_mmcNext_uncurry.comp
      ((ih (by omega)).prodMk (mmcPast_measurable_G G (by omega)))

theorem mmcPrefixEvent_measurableSet_past (G : ℕ → Ω → ℕ → ℝ) (z : ℕ → ℕ) (B : ℕ → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j)) (k : ℕ) :
    MeasurableSet[mmcPast G k] (mmcPrefixEvent G z B k) := by
  have e : mmcPrefixEvent G z B k =
      (⋂ j ∈ Finset.range (k + 1), {ω | mmcState (z 0) (fun i => G i ω) j = z j}) ∩
        ⋂ j ∈ Finset.range k, {ω | mmcHold (z j) (G j ω) ∈ B j} := by
    ext ω; simp [mmcPrefixEvent, Nat.lt_succ_iff]
  rw [e]
  refine (Finset.measurableSet_biInter _ fun j hj => ?_).inter
    (Finset.measurableSet_biInter _ fun j hj => ?_)
  · exact measurableSet_eq_fun (mmcPast_measurable_state G (z 0)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) measurable_const
  · exact (hB j).preimage ((measurable_mmcHold (z j)).comp
      (mmcPast_measurable_G G (Finset.mem_range.1 hj)))

theorem mmcPast_le (G : ℕ → Ω → ℕ → ℝ) (hG : ∀ i, Measurable (G i)) (k : ℕ) :
    mmcPast G k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hG i).comap_le

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- Independence of the next step vector from the past. -/
theorem mmc_indep_past (G : ℕ → Ω → ℕ → ℝ) (hG : ∀ i, Measurable (G i))
    (hind : iIndepFun G P) (k : ℕ) {E : Set Ω} (hE : MeasurableSet[mmcPast G k] E)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    P (E ∩ G k ⁻¹' S) = P E * P (G k ⁻¹' S) := by
  have hI := indep_iSup_of_disjoint (fun i => (hG i).comap_le)
    ((iIndepFun_iff_iIndep _ G P).1 hind) (S := Set.Iio k) (T := {k}) (by simp)
  refine (Indep_iff _ _ P).1 hI E _ hE ?_
  refine le_iSup₂ (f := fun i (_ : i ∈ ({k} : Set ℕ)) =>
    MeasurableSpace.comap (G i) MeasurableSpace.pi) k rfl _ ⟨S, hS, rfl⟩

/-- `P(D_k) = ∏_{j<k} P(z_j, z_{j+1}) Exp(λ + z_j μ)(B_j)`. -/
theorem mmc_prefixEvent_prob (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) (G : ℕ → Ω → ℕ → ℝ)
    (hG : ∀ i j, Measurable (fun ω => G i ω j))
    (hlaw : ∀ i j, HasLaw (fun ω => G i ω j) (expMeasure (mmcClockRate lam mu j)) P)
    (hwithin : ∀ i, iIndepFun (fun j ω => G i ω j) P) (hind : iIndepFun G P)
    (z : ℕ → ℕ) (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) (k : ℕ) :
    P (mmcPrefixEvent G z B k) = ∏ j ∈ Finset.range k,
      immigrationDeathKernel lam mu (z j) (z (j + 1)) *
        expMeasure (immigrationDeathRate lam mu (z j)) (B j) := by
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_pi_iff.2 (hG i)
  induction k with
  | zero =>
    have : mmcPrefixEvent G z B 0 = univ := by
      ext ω; simp [mmcPrefixEvent, mmcState]
    rw [this, measure_univ]; simp
  | succ k ih =>
    have hset : mmcPrefixEvent G z B (k + 1) = mmcPrefixEvent G z B k ∩
        G k ⁻¹' {c | mmcNext (z k) c = z (k + 1) ∧ mmcHold (z k) c ∈ B k} := by
      ext ω
      simp only [mmcPrefixEvent, mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun j hj => h1 j (by omega), fun j hj => h2 j (by omega)⟩, ?_, h2 k (by omega)⟩
        have := h1 (k + 1) le_rfl
        rw [← h1 k (by omega)]; exact this
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rcases Nat.lt_or_ge j (k + 1) with h | h
          · exact h1 j (by omega)
          · obtain rfl : j = k + 1 := by omega
            change mmcNext (mmcState (z 0) (fun i => G i ω) k) (G k ω) = z (k + 1)
            rw [h1 k le_rfl]; exact h3
        · rcases Nat.lt_or_ge j k with h | h
          · exact h2 j h
          · obtain rfl : j = k := by omega
            exact h4
    have hS : MeasurableSet {c : ℕ → ℝ | mmcNext (z k) c = z (k + 1) ∧ mmcHold (z k) c ∈ B k} :=
      ((measurableSet_singleton _).preimage
        (measurable_mmcNext_uncurry.comp (measurable_const.prodMk measurable_id))).inter
        ((hB k).preimage (measurable_mmcHold (z k)))
    rw [hset, mmc_indep_past P G hGm hind k (mmcPrefixEvent_measurableSet_past G z B hB k) hS, ih,
      Finset.prod_range_succ]
    congr 1
    exact mmc_step_law P lam mu hl hm (G k) (hG k) (hlaw k) (hwithin k) (z k) (z (k + 1)) (hB k)

/-- With the `k`-th holding time also constrained. -/
theorem mmc_prefixEvent_hold_prob (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    (G : ℕ → Ω → ℕ → ℝ)
    (hG : ∀ i j, Measurable (fun ω => G i ω j))
    (hlaw : ∀ i j, HasLaw (fun ω => G i ω j) (expMeasure (mmcClockRate lam mu j)) P)
    (hwithin : ∀ i, iIndepFun (fun j ω => G i ω j) P) (hind : iIndepFun G P)
    (z : ℕ → ℕ) (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) (k : ℕ) :
    P (mmcPrefixEvent G z B k ∩ G k ⁻¹' {c | mmcHold (z k) c ∈ B k}) =
      (∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
      ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j) := by
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_pi_iff.2 (hG i)
  show P (_ ∩ G k ⁻¹' (mmcHold (z k) ⁻¹' B k)) = _
  rw [mmc_indep_past P G hGm hind k (mmcPrefixEvent_measurableSet_past G z B hB k)
    ((hB k).preimage (measurable_mmcHold (z k))),
    mmc_prefixEvent_prob P lam mu hl hm G hG hlaw hwithin hind z B hB k,
    Finset.prod_mul_distrib, Finset.prod_range_succ _ k, mul_assoc]
  congr 2
  exact mmc_hold_law P lam mu hl hm (G k) (hG k) (hlaw k) (hwithin k) (z k) (hB k)

end Chain

/-! ### Laws on the sequence space `ℕ → ℕ × ℝ` -/

section SeqLaw

/-- The generating family `{ {n} × B }` of the σ-algebra of `ℕ × ℝ`. -/
def mmcAtomRect : Set (Set (ℕ × ℝ)) := {S | ∃ n : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧ S = {n} ×ˢ B}

theorem mmcAtomRect_generate : MeasurableSpace.generateFrom mmcAtomRect =
    (inferInstance : MeasurableSpace (ℕ × ℝ)) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, B, hB, rfl⟩
    exact (measurableSet_singleton n).prod hB
  · rw [← generateFrom_prod]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, -, t, ht, rfl⟩
    have e : s ×ˢ t = ⋃ n ∈ s, ({n} : Set ℕ) ×ˢ t := by
      ext ⟨a, b⟩; simp
    show MeasurableSet[MeasurableSpace.generateFrom mmcAtomRect] (s ×ˢ t)
    rw [e]
    exact MeasurableSet.biUnion s.to_countable fun n _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨n, t, ht, rfl⟩

theorem mmcAtomRect_isPiSystem : IsPiSystem mmcAtomRect := by
  rintro _ ⟨n, B, hB, rfl⟩ _ ⟨m, B', hB', rfl⟩ hne
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, ha', hb'⟩ := hne
  simp only [mem_singleton_iff] at ha ha'
  subst ha; subst ha'
  exact ⟨a, B ∩ B', hB.inter hB', by rw [Set.prod_inter_prod, Set.inter_self]⟩

theorem mmcAtomRect_spanning : IsCountablySpanning mmcAtomRect :=
  ⟨fun n => ({n} : Set ℕ) ×ˢ univ, fun n => ⟨n, univ, MeasurableSet.univ, rfl⟩, by
    ext ⟨a, b⟩; simp⟩

/-- Two probability laws on `ℕ → ℕ × ℝ` agreeing on all prefix events
`{s | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j}` coincide. -/
theorem mmc_seq_law_ext {μ ν : Measure (ℕ → ℕ × ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ), (∀ j, MeasurableSet (B j)) →
      μ {s | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j} =
        ν {s | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j}) : μ = ν := by
  -- finite-dimensional marginals on `range (N+1)`
  have hfin : ∀ N : ℕ, μ.map (Finset.range (N + 1)).restrict =
      ν.map (Finset.range (N + 1)).restrict := by
    intro N
    have hr := Finset.measurable_restrict (X := fun _ : ℕ => ℕ × ℝ) (Finset.range (N + 1))
    refine ext_of_generate_finite (pi univ '' pi univ fun _ => mmcAtomRect)
      (generateFrom_eq_pi (fun _ => mmcAtomRect_generate) (fun _ => mmcAtomRect_spanning)).symm
      (IsPiSystem.pi fun _ => mmcAtomRect_isPiSystem) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : ∀ i : Finset.range (N + 1), ∃ n : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧
          t i = {n} ×ˢ B := fun i => ht i (mem_univ i)
      choose n B hB hnB using ht'
      let z : ℕ → ℕ := fun j => if hj : j ∈ Finset.range (N + 1) then n ⟨j, hj⟩ else 0
      let B' : ℕ → Set ℝ := fun j => if hj : j ∈ Finset.range (N + 1) then B ⟨j, hj⟩ else univ
      have hB' : ∀ j, MeasurableSet (B' j) := fun j => by
        by_cases hj : j ∈ Finset.range (N + 1)
        · simp only [B', hj, dite_true]; exact hB _
        · simp only [B', hj, dite_false]; exact MeasurableSet.univ
      have hpre : (Finset.range (N + 1)).restrict ⁻¹' (pi univ t) =
          {s : ℕ → ℕ × ℝ | ∀ j ≤ N, (s j).1 = z j ∧ (s j).2 ∈ B' j} := by
        ext s
        simp only [mem_preimage, mem_pi, mem_univ, true_implies, Finset.restrict, mem_ofPred_eq]
        constructor
        · intro hs j hj
          have hj' : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
          have := hs ⟨j, hj'⟩
          rw [hnB] at this
          simp only [z, B', dite_eq_left hj']
          simpa [Set.mem_prod] using this
        · intro hs i
          have hi : (i : ℕ) ≤ N := by have := Finset.mem_range.1 i.2; omega
          rw [hnB]
          have := hs i hi
          simp only [z, B', dite_eq_left i.2] at this
          simpa [Set.mem_prod] using this
      have hmeas : MeasurableSet (pi univ t) := by
        refine MeasurableSet.univ_pi fun i => ?_
        rw [hnB]; exact (measurableSet_singleton _).prod (hB i)
      rw [Measure.map_apply hr hmeas, Measure.map_apply hr hmeas, hpre]
      exact h N z B' hB'
    · rw [Measure.map_apply hr MeasurableSet.univ, Measure.map_apply hr MeasurableSet.univ]
      simp
  -- projective uniqueness
  have hproj : IsProjectiveLimit ν (fun I : Finset ℕ => μ.map I.restrict) := by
    intro I
    have hI := Finset.subset_range_sup_succ I
    have h1 := Finset.measurable_restrict (X := fun _ : ℕ => ℕ × ℝ) (Finset.range ((I.sup id).succ))
    have h2 := Finset.measurable_restrict₂ (X := fun _ : ℕ => ℕ × ℝ) hI
    show ν.map I.restrict = μ.map I.restrict
    rw [← Finset.restrict₂_comp_restrict hI, ← Measure.map_map h2 h1, ← Measure.map_map h2 h1]
    rw [hfin (I.sup id)]
  exact (IsProjectiveLimit.unique (fun I => rfl) hproj)

end SeqLaw

/-! ### Path functionals of a sequence of (state, holding time) pairs -/

section SeqPath

/-- `X_t = Z_{N_t}` where `N_t` counts the jump times `S_n = τ_0 + ⋯ + τ_{n-1} ≤ t`. -/
def mmcSeqPath (s : ℕ → ℕ × ℝ) (t : ℝ≥0) : ℕ :=
  (s (sourcePoissonCount (fun k => (s k).2) t)).1

/-- `T_∞ = ∑_n τ_n`. -/
def mmcSeqExplosion (s : ℕ → ℕ × ℝ) : ℝ≥0∞ :=
  nonExplosionTotalTime (fun k (s : ℕ → ℕ × ℝ) => ENNReal.ofReal (s k).2) s

/-- The path on `[0, T_∞)`, with a cemetery value from `T_∞` on. -/
def mmcSeqKilledPath (s : ℕ → ℕ × ℝ) (t : ℝ≥0) : ℕ ⊕ Unit :=
  if (t : ℝ≥0∞) < mmcSeqExplosion s then Sum.inl (mmcSeqPath s t) else Sum.inr ()

/-- The marked jump sequence `(Z_n, S_n)`. -/
def mmcSeqJumps (s : ℕ → ℕ × ℝ) (n : ℕ) : ℕ × ℝ :=
  ((s n).1, ∑ k ∈ Finset.range n, (s k).2)

theorem measurable_mmcSeqPath : Measurable mmcSeqPath := by
  refine measurable_pi_iff.2 fun t => ?_
  have hN : Measurable (fun s : ℕ → ℕ × ℝ => sourcePoissonCount (fun k => (s k).2) t) :=
    (measurable_sourcePoissonCount t).comp
      (measurable_pi_iff.2 fun k => measurable_snd.comp (measurable_pi_apply k))
  have hev : Measurable (fun p : (ℕ → ℕ × ℝ) × ℕ => (p.1 p.2).1) :=
    measurable_from_prod_countable_left (fun n => measurable_fst.comp (measurable_pi_apply n))
  exact hev.comp (measurable_id.prodMk hN)

theorem measurable_mmcSeqExplosion : Measurable mmcSeqExplosion := by
  unfold mmcSeqExplosion nonExplosionTotalTime nonExplosionPartialTime
  refine Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => ?_
  exact ENNReal.measurable_ofReal.comp (measurable_snd.comp (measurable_pi_apply k))

theorem measurable_mmcSeqKilledPath : Measurable mmcSeqKilledPath := by
  refine measurable_pi_iff.2 fun t => ?_
  refine Measurable.ite (measurableSet_lt measurable_const measurable_mmcSeqExplosion) ?_
    measurable_const
  exact measurable_inl.comp ((measurable_pi_apply t).comp measurable_mmcSeqPath)

theorem measurable_mmcSeqJumps : Measurable mmcSeqJumps := by
  refine measurable_pi_iff.2 fun n => ?_
  exact (measurable_fst.comp (measurable_pi_apply n)).prodMk
    (Finset.measurable_sum _ fun k _ => measurable_snd.comp (measurable_pi_apply k))

end SeqPath

/-! ### The clock model of lines 2123–2149 -/

/-- The M/M/∞ queue built from exponential clocks (ch-poisson.tex 2123–2149), on an
original probability space: an initial number of atoms `X_0`, and for each step `k` a fresh
clock vector `clock k = (A, V_1, V_2, …)` with `A ∼ Exp(λ)` (arrival) and `V_i ∼ Exp(μ)`
(survival of the `i`-th present atom), all coordinates independent; the clock vectors of the
different steps are independent and independent of `X_0` (renewal after `T`, line 2144). -/
structure SourceMMInfClockModel (Ω : Type*) [MeasurableSpace Ω] (lam mu : ℝ) where
  measure : Measure Ω
  probability : IsProbabilityMeasure measure
  lam_pos : 0 < lam
  mu_pos : 0 < mu
  initial : Ω → ℕ
  measurable_initial : Measurable initial
  clock : ℕ → Ω → ℕ → ℝ
  measurable_clock : ∀ k j, Measurable (fun ω => clock k ω j)
  clock_law : ∀ k j, HasLaw (fun ω => clock k ω j) (expMeasure (mmcClockRate lam mu j)) measure
  indep_within : ∀ k, iIndepFun (fun j ω => clock k ω j) measure
  indep_steps : iIndepFun clock measure
  indep_initial : IndepFun initial (fun ω k => clock k ω) measure

namespace SourceMMInfClockModel
variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ}

/-- Number of atoms after the `k`-th jump: `Z_0 = X_0`, `Z_{k+1} = Z_k ± 1`. -/
def state (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (ω : Ω) : ℕ :=
  mmcState (M.initial ω) (fun i => M.clock i ω) k

/-- `T_k = min(A, V_1, …, V_{Z_k})` for the clock vector of step `k`. -/
def hold (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (ω : Ω) : ℝ :=
  mmcHold (M.state k ω) (M.clock k ω)

def seq (M : SourceMMInfClockModel Ω lam mu) (ω : Ω) (k : ℕ) : ℕ × ℝ := (M.state k ω, M.hold k ω)

/-- `X_t` (number of atoms at time `t`). -/
def path (M : SourceMMInfClockModel Ω lam mu) (ω : Ω) : ℝ≥0 → ℕ := mmcSeqPath (M.seq ω)

def killedPath (M : SourceMMInfClockModel Ω lam mu) (ω : Ω) : ℝ≥0 → ℕ ⊕ Unit :=
  mmcSeqKilledPath (M.seq ω)

theorem state_succ (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (ω : Ω) :
    M.state (k + 1) ω = if M.hold k ω = M.clock k ω 0 then M.state k ω + 1 else M.state k ω - 1 :=
  rfl

theorem path_apply (M : SourceMMInfClockModel Ω lam mu) (ω : Ω) (t : ℝ≥0) :
    M.path ω t = M.state (sourcePoissonCount (fun k => M.hold k ω) t) ω := rfl

theorem measurable_state (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) :
    Measurable (M.state k) := by
  induction k with
  | zero => exact M.measurable_initial
  | succ k ih =>
    exact measurable_mmcNext_uncurry.comp (ih.prodMk (measurable_pi_iff.2 (M.measurable_clock k)))

theorem measurable_hold (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) :
    Measurable (M.hold k) := by
  have h : Measurable (fun p : (ℕ → ℝ) × ℕ => mmcHold p.2 p.1) :=
    measurable_from_prod_countable_left (fun n => measurable_mmcHold n)
  exact h.comp ((measurable_pi_iff.2 (M.measurable_clock k)).prodMk (M.measurable_state k))

theorem measurable_seq (M : SourceMMInfClockModel Ω lam mu) : Measurable M.seq :=
  measurable_pi_iff.2 fun k => (M.measurable_state k).prodMk (M.measurable_hold k)

/-- Prefix probabilities of the clock model:
`P(Z_j = z_j, T_j ∈ B_j, j ≤ k) = P(X_0 = z_0) ∏_{j<k} P(z_j,z_{j+1}) ∏_{j≤k} Exp(λ+z_jμ)(B_j)`. -/
theorem prefix_prob (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (z : ℕ → ℕ) (B : ℕ → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j)) :
    M.measure {ω | ∀ j ≤ k, M.state j ω = z j ∧ M.hold j ω ∈ B j} =
      M.measure (M.initial ⁻¹' {z 0}) *
        ((∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j)) := by
  have := M.probability
  let Gall : Ω → ℕ → ℕ → ℝ := fun ω i => M.clock i ω
  let T : Set (ℕ → ℕ → ℝ) := mmcPrefixEvent (fun i g => g i) z B k ∩
    (fun g => g k) ⁻¹' {c | mmcHold (z k) c ∈ B k}
  have hT : MeasurableSet T :=
    (mmcPast_le _ (fun i => measurable_pi_apply i) k _
      (mmcPrefixEvent_measurableSet_past _ z B hB k)).inter
      ((hB k).preimage ((measurable_mmcHold (z k)).comp (measurable_pi_apply k)))
  have hset : {ω | ∀ j ≤ k, M.state j ω = z j ∧ M.hold j ω ∈ B j} =
      M.initial ⁻¹' {z 0} ∩ Gall ⁻¹' T := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, T, mmcPrefixEvent,
      Gall, state, hold]
    constructor
    · intro h
      have h0 : M.initial ω = z 0 := (h 0 (Nat.zero_le _)).1
      rw [h0] at h
      refine ⟨h0, ⟨fun j hj => (h j hj).1, fun j hj => ?_⟩, ?_⟩
      · have := (h j hj.le).2; rwa [(h j hj.le).1] at this
      · have := (h k le_rfl).2; rwa [(h k le_rfl).1] at this
    · rintro ⟨h0, ⟨h1, h2⟩, h3⟩ j hj
      rw [h0]
      refine ⟨h1 j hj, ?_⟩
      rw [h1 j hj]
      rcases Nat.lt_or_ge j k with h | h
      · exact h2 j h
      · obtain rfl : j = k := by omega
        exact h3
  have hG : Measurable Gall := measurable_pi_iff.2 fun i =>
    measurable_pi_iff.2 (M.measurable_clock i)
  rw [hset, M.indep_initial.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) hT]
  congr 1
  exact mmc_prefixEvent_hold_prob M.measure lam mu M.lam_pos M.mu_pos M.clock M.measurable_clock
    M.clock_law M.indep_within M.indep_steps z B hB k

end SourceMMInfClockModel

/-! ### The course's construction from `(λ, P)` -/

section Ctmc
variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The (state, holding time) sequence `(Y_k, A(Y_k, k))` of the course's construction. -/
def mmcCtmcSeq (C : SourceCtmcRawConstruction Ω' ℕ) (ω : Ω') (k : ℕ) : ℕ × ℝ :=
  (C.chain.trajectory ω k, sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω)

theorem measurable_mmcCtmcSeq (C : SourceCtmcRawConstruction Ω' ℕ) : Measurable (mmcCtmcSeq C) :=
  measurable_pi_iff.2 fun k =>
    (ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain k).prodMk
      (sourceCtmcWait_measurable _
        (fun k => ProSto.Markov.sourceMarkovProcess_coordinate_measurable C.chain k) _
        C.measurable_waits k)

/-- Prefix probabilities of the course's construction:
`P(Y_j = z_j, τ_j ∈ B_j, j ≤ k) = ν(z_0) ∏_{j<k} P(z_j,z_{j+1}) ∏_{j≤k} Exp(λ(z_j))(B_j)`. -/
theorem mmc_ctmc_prefix_prob (C : SourceCtmcRawConstruction Ω' ℕ) (k : ℕ) (z : ℕ → ℕ)
    (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    C.chain.measure {ω | ∀ j ≤ k, (mmcCtmcSeq C ω j).1 = z j ∧ (mmcCtmcSeq C ω j).2 ∈ B j} =
      C.chain.initialLaw (z 0) *
        ((∏ j ∈ Finset.range k, C.chain.transition (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (C.rate (z j)) (B j)) := by
  have := C.chain.probability
  let H : Set (ℕ → ℕ) := {y | ∀ j ≤ k, y j = z j}
  let W : Set (ℕ × ℕ → ℝ) := {a | ∀ j ≤ k, a (z j, j) ∈ B j}
  have hH : MeasurableSet H := by
    have : H = ⋂ j ∈ Finset.range (k + 1), (fun y : ℕ → ℕ => y j) ⁻¹' {z j} := by
      ext y; simp [H, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      (measurableSet_singleton _).preimage (measurable_pi_apply j)
  have hW : MeasurableSet W := by
    have : W = ⋂ j ∈ Finset.range (k + 1), (fun a : ℕ × ℕ → ℝ => a (z j, j)) ⁻¹' B j := by
      ext a; simp [W, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => (hB j).preimage (measurable_pi_apply _)
  have hset : {ω | ∀ j ≤ k, (mmcCtmcSeq C ω j).1 = z j ∧ (mmcCtmcSeq C ω j).2 ∈ B j} =
      C.chain.trajectory ⁻¹' H ∩ (fun ω q => C.waits q ω) ⁻¹' W := by
    ext ω
    simp only [mmcCtmcSeq, sourceCtmcWait, mem_ofPred_eq, mem_inter_iff, mem_preimage, H, W]
    constructor
    · intro h
      exact ⟨fun j hj => (h j hj).1, fun j hj => by have := (h j hj).2; rwa [(h j hj).1] at this⟩
    · rintro ⟨h1, h2⟩ j hj
      exact ⟨h1 j hj, by rw [h1 j hj]; exact h2 j hj⟩
  rw [hset, C.independent_chain_waits.measure_inter_preimage_eq_mul _ _ hH hW, ← mul_assoc]
  congr 1
  · -- the embedded chain
    have := ProSto.Markov.sourceMarkovProcess_prefix_probability C.chain k (fun i => z i.val)
    simp only at this
    rw [Fin.prod_univ_eq_prod_range (fun i => C.chain.transition (z i) (z (i + 1)))] at this
    rw [show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl] at this
    rw [← this]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, H]
    exact ⟨fun h i => h i.val (Nat.lt_succ_iff.1 i.2), fun h j hj => h ⟨j, Nat.lt_succ_iff.2 hj⟩⟩
  · -- the clocks
    let idx : ℕ → ℕ × ℕ := fun j => (z j, j)
    have hinj : Set.InjOn idx (Finset.range (k + 1) : Set ℕ) := fun a _ b _ h =>
      (Prod.ext_iff.1 h).2
    have hW' : (fun ω q => C.waits q ω) ⁻¹' W =
        ⋂ q ∈ (Finset.range (k + 1)).image idx, C.waits q ⁻¹' B q.2 := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, W, mem_iInter, Finset.mem_image, Finset.mem_range,
        idx]
      constructor
      · rintro h q ⟨j, hj, rfl⟩; exact h j (by omega)
      · intro h j hj; exact h (z j, j) ⟨j, by omega, rfl⟩
    rw [hW', C.independent_waits.measure_inter_preimage_eq_mul _ (fun q _ => hB q.2),
      Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← (C.wait_law (z j, j)).map_eq, Measure.map_apply (C.measurable_waits _) (hB j)]

theorem mmcCtmc_path_eq (C : SourceCtmcRawConstruction Ω' ℕ) :
    C.path = mmcSeqPath ∘ mmcCtmcSeq C := rfl

theorem mmcCtmc_killedPath_eq (C : SourceCtmcRawConstruction Ω' ℕ) :
    C.killedPath = mmcSeqKilledPath ∘ mmcCtmcSeq C := rfl

end Ctmc

/-! ### Source endpoints -/

section Endpoints
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {lam mu : ℝ}

/-- Line 2143: from a state `n = 0` only the arrival clock `A` is present: `T = A` and the
next state is `1`. -/
theorem source_mminf_clock_zero_state (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (ω : Ω)
    (h : M.state k ω = 0) : M.hold k ω = M.clock k ω 0 ∧ M.state (k + 1) ω = 1 := by
  have hh : M.hold k ω = M.clock k ω 0 := by
    simp [SourceMMInfClockModel.hold, h, mmcHold]
  refine ⟨hh, ?_⟩
  rw [SourceMMInfClockModel.state_succ, ite_eq_left hh, h]

/-- Lines 2143–2149 (clock model side): the construction renewed independently after each
jump time gives the finite-dimensional laws of a continuous-time Markov chain with rates
`λ(n) = λ + nμ` and kernel `P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`:
`P(Z_j = z_j, T_j ∈ B_j, j ≤ k) = P(X_0 = z_0) ∏_{j<k} P(z_j, z_{j+1}) ∏_{j≤k} Exp(λ(z_j))(B_j)`. -/
theorem source_mminf_clock_prefix_law (M : SourceMMInfClockModel Ω lam mu) (k : ℕ) (z : ℕ → ℕ)
    (B : ℕ → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    M.measure {ω | ∀ j ≤ k, M.state j ω = z j ∧ M.hold j ω ∈ B j} =
      M.measure (M.initial ⁻¹' {z 0}) *
        ((∏ j ∈ Finset.range k, immigrationDeathKernel lam mu (z j) (z (j + 1))) *
          ∏ j ∈ Finset.range (k + 1), expMeasure (immigrationDeathRate lam mu (z j)) (B j)) :=
  M.prefix_prob k z B hB

/-- Lines 2143–2149: the sequence (states, holding times) of the clock model has the same
law as that of the course's continuous-time Markov chain built from the rates
`λ(n) = λ + nμ`, the kernel `P` and the same initial law (on any probability space). -/
theorem source_mminf_clock_seq_law (M : SourceMMInfClockModel Ω lam mu)
    (C : SourceCtmcRawConstruction Ω' ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = M.measure (M.initial ⁻¹' {z})) :
    M.measure.map M.seq = C.chain.measure.map (mmcCtmcSeq C) := by
  have := M.probability
  have := C.chain.probability
  refine mmc_seq_law_ext fun k z B hB => ?_
  have hmeas : MeasurableSet {s : ℕ → ℕ × ℝ | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j} := by
    have : {s : ℕ → ℕ × ℝ | ∀ j ≤ k, (s j).1 = z j ∧ (s j).2 ∈ B j} =
        ⋂ j ∈ Finset.range (k + 1), (fun s : ℕ → ℕ × ℝ => s j) ⁻¹' ({z j} ×ˢ B j) := by
      ext s; simp [Nat.lt_succ_iff, Set.mem_prod]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ =>
      ((measurableSet_singleton _).prod (hB j)).preimage (measurable_pi_apply j)
  rw [Measure.map_apply M.measurable_seq hmeas, Measure.map_apply (measurable_mmcCtmcSeq C) hmeas]
  have e1 := M.prefix_prob k z B hB
  have e2 := mmc_ctmc_prefix_prob C k z B hB
  rw [hrate, hK, hinit] at e2
  exact e1.trans e2.symm

/-- Lines 2143–2149: the M/M/∞ queue-length process built from the clocks "corresponds to"
the continuous-time Markov chain on `ℕ` with rates `λ(n) = λ + nμ` and kernel
`P(n,·) = λ/(λ+nμ) δ_{n+1} + nμ/(λ+nμ) δ_{n-1}`: for any construction `C` of that chain
(course's construction: embedded chain with kernel `P`, independent exponential clocks
of rates `λ(·)`, no non-explosion assumption) with the same initial law, the marked jump
sequences `(Z_n, S_n)`, the paths `(X_t)_{t ≥ 0}` and the paths killed at `T_∞` have the
same laws. -/
theorem source_mminf_clock_is_ctmc (M : SourceMMInfClockModel Ω lam mu)
    (C : SourceCtmcRawConstruction Ω' ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = M.measure (M.initial ⁻¹' {z})) :
    M.measure.map (mmcSeqJumps ∘ M.seq) = C.chain.measure.map (mmcSeqJumps ∘ mmcCtmcSeq C) ∧
    M.measure.map M.path = C.chain.measure.map C.path ∧
    M.measure.map M.killedPath = C.chain.measure.map C.killedPath := by
  have h := source_mminf_clock_seq_law M C hrate hK hinit
  have hM := M.measurable_seq
  have hC := measurable_mmcCtmcSeq C
  refine ⟨?_, ?_, ?_⟩
  · rw [← Measure.map_map measurable_mmcSeqJumps hM, ← Measure.map_map measurable_mmcSeqJumps hC, h]
  · rw [mmcCtmc_path_eq, show M.path = mmcSeqPath ∘ M.seq from rfl,
      ← Measure.map_map measurable_mmcSeqPath hM, ← Measure.map_map measurable_mmcSeqPath hC, h]
  · rw [mmcCtmc_killedPath_eq, show M.killedPath = mmcSeqKilledPath ∘ M.seq from rfl,
      ← Measure.map_map measurable_mmcSeqKilledPath hM,
      ← Measure.map_map measurable_mmcSeqKilledPath hC, h]

/-- Same, for the course's non-explosive construction (`SourceCtmcOriginalConstruction`), e.g.
`immigrationDeathConstruction`. -/
theorem source_mminf_clock_is_ctmc_original (M : SourceMMInfClockModel Ω lam mu)
    (C : SourceCtmcOriginalConstruction Ω' ℕ) (hrate : C.rate = immigrationDeathRate lam mu)
    (hK : C.chain.transition = immigrationDeathKernel lam mu)
    (hinit : ∀ z, C.chain.initialLaw z = M.measure (M.initial ⁻¹' {z})) :
    M.measure.map M.seq = C.chain.measure.map (mmcCtmcSeq C.toRaw) ∧
    M.measure.map M.path = C.chain.measure.map C.path :=
  ⟨source_mminf_clock_seq_law M C.toRaw hrate hK hinit,
    (source_mminf_clock_is_ctmc M C.toRaw hrate hK hinit).2.1⟩

end Endpoints

end ProSto.Poisson
