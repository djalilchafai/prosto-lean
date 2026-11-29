import ProSto.Gaussian.ConditionalRegressionKernel
import ProSto.Gaussian.VgcovSourceIndependence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Partiel 2026–2027, exercice « Pont gaussien »

Source: `partiel-prosto-2026-2027.tex`, statement lines 97–115, solution
("Éléments de solution") lines 375–425.

* Model (l. 99–102): `(ξ_n)_{n ≥ 1}` independent `𝒩(0,1)` real random variables
  (measurable maps on a probability space), `S_0 = 0`, `S_{n+1} = S_n + ξ_{n+1}`.
  We index the sequence by `ℕ` and only use `ξ (i+1)`, `i : ℕ` (the value `ξ 0` is
  irrelevant and unconstrained). `partiel2627PontWalk ξ n = ξ 1 + ⋯ + ξ n`, and
  `partiel2627_pont_walk_unique` shows it is the unique solution of the recurrence.
* Question 1 (l. 104–105) and its solution (l. 378–386).
* Question 2 (l. 106) and its solution (l. 389–399).
* Question 3 (l. 107–109) and its solution (l. 401–410).
* Question 4 (l. 110–112) and its solution (l. 411–422).

Conditional laws are formalized as versions of `condDistrib`: an explicit Markov
kernel, given by the source formula for *every* `x`, which is equal to
`condDistrib` almost everywhere for the law of `S_n` (uniqueness of disintegration).
The instance `[IsProbabilityMeasure P]` in questions 2 and 4 is only needed for
`condDistrib` to typecheck; it is implied by the model (`Partiel2627PontModel.isProbabilityMeasure`).
"Centered" is stated coordinatewise (`E[S_k] = 0`). Satisfiability of the model:
`partiel2627_pont_model_satisfiable`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

noncomputable section
namespace ProSto.Exams

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

set_option linter.unusedSectionVars false

/-- The hypotheses of the model (l. 99–102): `(ξ_n)_{n≥1}` are measurable,
independent, of law `𝒩(0,1)`. -/
structure Partiel2627PontModel (P : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i : ℕ, Measurable (ξ (i + 1))
  indep : iIndepFun (fun i : ℕ => ξ (i + 1)) P
  law : ∀ i : ℕ, HasLaw (ξ (i + 1)) (gaussianReal 0 1) P

/-- The Gaussian random walk `S_n = ξ_1 + ⋯ + ξ_n` (l. 99–101). -/
def partiel2627PontWalk (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ξ (i + 1) ω

/-- The bridge `B_k = S_k - (k/n) S_n` (l. 107). -/
def partiel2627PontBridge (ξ : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  partiel2627PontWalk ξ k ω - ((k : ℝ) / n) * partiel2627PontWalk ξ n ω

/-! ### The model (l. 99–102) -/

theorem partiel2627_pont_walk_zero (ξ : ℕ → Ω → ℝ) : partiel2627PontWalk ξ 0 = 0 := by
  funext ω; simp [partiel2627PontWalk]

theorem partiel2627_pont_walk_succ (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partiel2627PontWalk ξ (n + 1) ω = partiel2627PontWalk ξ n ω + ξ (n + 1) ω := by
  simp [partiel2627PontWalk, Finset.sum_range_succ]

/-- Definitional claim (l. 99–102): the recurrence `S_0 = 0`, `S_{n+1} = S_n + ξ_{n+1}`
has the unique solution `partiel2627PontWalk ξ`. -/
theorem partiel2627_pont_walk_unique (ξ : ℕ → Ω → ℝ) (S : ℕ → Ω → ℝ)
    (h0 : ∀ ω, S 0 ω = 0) (hs : ∀ n ω, S (n + 1) ω = S n ω + ξ (n + 1) ω) :
    S = partiel2627PontWalk ξ := by
  funext n ω
  induction n with
  | zero => simp [h0, partiel2627PontWalk]
  | succ n ih => rw [hs, ih, partiel2627_pont_walk_succ]

/-- Kronecker form of the walk inside a horizon `N ≥ k`. -/
lemma partiel2627_pont_walk_eq_fin_sum (ξ : ℕ → Ω → ℝ) {N k : ℕ} (hk : k ≤ N) (ω : Ω) :
    partiel2627PontWalk ξ k ω =
      ∑ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else 0) * ξ ((i : ℕ) + 1) ω := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < k then (1 : ℝ) else 0) * ξ (i + 1) ω)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset]
  rfl

/-- The model hypotheses are satisfiable: canonical coordinates under the infinite product
of `𝒩(0,1)`. -/
theorem partiel2627_pont_model_satisfiable :
    Partiel2627PontModel (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1))
      (fun i (ω : ℕ → ℝ) => ω i) := by
  refine ⟨fun i => measurable_pi_apply _, ?_, fun i => ⟨(measurable_pi_apply _).aemeasurable, ?_⟩⟩
  · have hind := iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
    exact hind.precomp (g := fun i : ℕ => i + 1) (fun a b hab => by simpa using hab)
  · exact Measure.infinitePi_map_eval _ (i + 1)

section Model

variable {ξ : ℕ → Ω → ℝ}

lemma Partiel2627PontModel.isProbabilityMeasure (h : Partiel2627PontModel P ξ) :
    IsProbabilityMeasure P :=
  ((h.law 0).hasGaussianLaw).isProbabilityMeasure

/-- The noise vector `(ξ_1, …, ξ_N)` is Gaussian. -/
lemma Partiel2627PontModel.noise_gaussian (h : Partiel2627PontModel P ξ) (N : ℕ) :
    HasGaussianLaw (fun ω (i : Fin N) => ξ ((i : ℕ) + 1) ω) P := by
  have hind : iIndepFun (fun i : Fin N => ξ ((i : ℕ) + 1)) P :=
    h.indep.precomp (g := fun i : Fin N => (i : ℕ)) Fin.val_injective
  exact iIndepFun.hasGaussianLaw (fun i => (h.law i).hasGaussianLaw) hind

lemma Partiel2627PontModel.walk_measurable (h : Partiel2627PontModel P ξ) (k : ℕ) :
    Measurable (partiel2627PontWalk ξ k) := by
  unfold partiel2627PontWalk
  exact Finset.measurable_sum _ (fun i _ => h.measurable i)

/-- The walk vector `(S_0, …, S_N)` is Gaussian: it is the linear image of `(ξ_1, …, ξ_N)`. -/
lemma Partiel2627PontModel.walk_vector_gaussian (h : Partiel2627PontModel P ξ) (N : ℕ) :
    HasGaussianLaw (fun ω (k : Fin (N + 1)) => partiel2627PontWalk ξ k ω) P := by
  let A : Matrix (Fin (N + 1)) (Fin N) ℝ := fun k i => if (i : ℕ) < k then 1 else 0
  have hg := (h.noise_gaussian N).map_fun (Matrix.mulVecLin A).toContinuousLinearMap
  convert hg using 1
  funext ω
  funext k
  simp only [LinearMap.coe_toContinuousLinearMap', A]
  exact partiel2627_pont_walk_eq_fin_sum ξ (Nat.lt_succ_iff.mp k.isLt) ω

lemma Partiel2627PontModel.walk_gaussian (h : Partiel2627PontModel P ξ) (k : ℕ) :
    HasGaussianLaw (partiel2627PontWalk ξ k) P :=
  (h.walk_vector_gaussian k).eval (Fin.last k)

lemma Partiel2627PontModel.walk_memLp (h : Partiel2627PontModel P ξ) (k : ℕ) :
    MemLp (partiel2627PontWalk ξ k) 2 P :=
  (h.walk_gaussian k).memLp_two

lemma Partiel2627PontModel.noise_memLp (h : Partiel2627PontModel P ξ) (i : ℕ) :
    MemLp (ξ (i + 1)) 2 P :=
  (h.law i).hasGaussianLaw.memLp_two

lemma Partiel2627PontModel.noise_mean (h : Partiel2627PontModel P ξ) (i : ℕ) :
    P[ξ (i + 1)] = 0 := by
  rw [(h.law i).integral_eq, integral_id_gaussianReal]

/-- Centering: `E[S_k] = 0`. -/
lemma Partiel2627PontModel.walk_mean (h : Partiel2627PontModel P ξ) (k : ℕ) :
    P[partiel2627PontWalk ξ k] = 0 := by
  unfold partiel2627PontWalk
  rw [integral_finsetSum _ (fun i _ => (h.law i).hasGaussianLaw.integrable)]
  simp [h.noise_mean]

lemma Partiel2627PontModel.noise_cov_eq_moment (h : Partiel2627PontModel P ξ) (i j : ℕ) :
    cov[ξ (i + 1), ξ (j + 1); P] = P[fun ω => ξ (i + 1) ω * ξ (j + 1) ω] := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.noise_memLp i) (h.noise_memLp j), h.noise_mean, h.noise_mean,
    mul_zero, sub_zero]
  rfl

/-- `E(ξ_i ξ_j) = 1_{i=j}` (l. 383–384). -/
lemma Partiel2627PontModel.noise_moment (h : Partiel2627PontModel P ξ) (i j : ℕ) :
    P[fun ω => ξ (i + 1) ω * ξ (j + 1) ω] = if i = j then 1 else 0 := by
  have := h.isProbabilityMeasure
  rw [← h.noise_cov_eq_moment]
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (h.measurable i).aemeasurable, (h.law i).variance_eq,
      variance_id_gaussianReal]
    simp
  · rw [(h.indep.indepFun hij).covariance_eq_zero (h.noise_memLp i) (h.noise_memLp j)]
    simp [hij]

/-- `Cov(S_k,S_ℓ) = ∑_{i ≤ k} ∑_{j ≤ ℓ} E(ξ_i ξ_j)` (l. 381–383). -/
lemma Partiel2627PontModel.walk_cov_double_sum (h : Partiel2627PontModel P ξ) (k l : ℕ) :
    cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ l; P] =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        P[fun ω => ξ (i + 1) ω * ξ (j + 1) ω] := by
  have := h.isProbabilityMeasure
  unfold partiel2627PontWalk
  rw [covariance_fun_sum_fun_sum' (X := fun i => ξ (i + 1)) (Y := fun j => ξ (j + 1))
    (fun i _ => h.noise_memLp i) (fun j _ => h.noise_memLp j)]
  simp_rw [h.noise_cov_eq_moment]

/-- `Cov(S_k,S_ℓ) = min(k,ℓ)` (l. 105, 381–385), for all `k, ℓ ≥ 0`. -/
theorem Partiel2627PontModel.walk_cov (h : Partiel2627PontModel P ξ) (k l : ℕ) :
    cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ l; P] = (min k l : ℕ) := by
  rw [h.walk_cov_double_sum]
  simp_rw [h.noise_moment]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_ite_eq (Finset.range l) i (fun _ => (1 : ℝ)))]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [show (Finset.range k).filter (fun i => i ∈ Finset.range l) = Finset.range (min k l) by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp

/-- Any linear image of the walk vector `(S_0, …, S_N)` is Gaussian. -/
lemma Partiel2627PontModel.walk_image_gaussian (h : Partiel2627PontModel P ξ) (N : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : (Fin (N + 1) → ℝ) →ₗ[ℝ] F) :
    HasGaussianLaw (fun ω => L (fun k : Fin (N + 1) => partiel2627PontWalk ξ k ω)) P :=
  (h.walk_vector_gaussian N).map_fun (LinearMap.toContinuousLinearMap L)

/-! ### Question 1 (l. 104–105) and its solution (l. 378–386) -/

/-- **Question 1** (l. 104–105): `(S_1, …, S_n)` is a centered Gaussian vector and
`Cov(S_k, S_ℓ) = min(k, ℓ)` (here for all `k, ℓ ≥ 0`). -/
theorem partiel2627_pont_q1 (h : Partiel2627PontModel P ξ) (n : ℕ) :
    HasGaussianLaw (fun ω (k : Fin n) => partiel2627PontWalk ξ ((k : ℕ) + 1) ω) P ∧
      (∀ k : Fin n, P[partiel2627PontWalk ξ ((k : ℕ) + 1)] = 0) ∧
      ∀ k l : ℕ, cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ l; P] = (min k l : ℕ) := by
  refine ⟨?_, fun k => h.walk_mean _, h.walk_cov⟩
  have hg := h.walk_image_gaussian n (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin n → Fin (n + 1)))
  convert hg using 1
  funext ω k
  simp [LinearMap.funLeft_apply]

/-- **Solution of question 1** (l. 378–386): `(S_1, …, S_n)` is the image of the Gaussian
vector `(ξ_1, …, ξ_n)` by a linear map (hence Gaussian, centered), and
`Cov(S_k,S_ℓ) = ∑_{i ≤ k} ∑_{j ≤ ℓ} E(ξ_i ξ_j) = ∑ 1_{i=j} = min(k,ℓ)`. -/
theorem partiel2627_pont_sol_q1 (h : Partiel2627PontModel P ξ) (n : ℕ) :
    HasGaussianLaw (fun ω (i : Fin n) => ξ ((i : ℕ) + 1) ω) P ∧
      (∃ A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ ω,
        (fun k : Fin n => partiel2627PontWalk ξ ((k : ℕ) + 1) ω) =
          A (fun i : Fin n => ξ ((i : ℕ) + 1) ω)) ∧
      HasGaussianLaw (fun ω (k : Fin n) => partiel2627PontWalk ξ ((k : ℕ) + 1) ω) P ∧
      (∀ k : Fin n, P[partiel2627PontWalk ξ ((k : ℕ) + 1)] = 0) ∧
      ∀ k l : ℕ,
        cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ l; P] =
            ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
              P[fun ω => ξ (i + 1) ω * ξ (j + 1) ω] ∧
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
              P[fun ω => ξ (i + 1) ω * ξ (j + 1) ω]) =
            ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l, (if i = j then (1 : ℝ) else 0) ∧
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l, (if i = j then (1 : ℝ) else 0)) =
            (min k l : ℕ) := by
  obtain ⟨hq1g, hq1m, hq1c⟩ := partiel2627_pont_q1 h n
  refine ⟨h.noise_gaussian n, ⟨Matrix.mulVecLin
    (fun (k i : Fin n) => if (i : ℕ) < (k : ℕ) + 1 then (1 : ℝ) else 0), fun ω => ?_⟩,
    hq1g, hq1m, fun k l => ⟨h.walk_cov_double_sum k l, ?_, ?_⟩⟩
  · funext k
    exact partiel2627_pont_walk_eq_fin_sum ξ (Nat.succ_le_of_lt k.isLt) ω
  · simp_rw [h.noise_moment]
  · rw [← hq1c, h.walk_cov_double_sum]
    simp_rw [h.noise_moment]

/-! ### Question 2 (l. 106) and its solution (l. 389–399) -/

/-- **Solution of question 2**, first step (l. 389–391): for `0 ≤ k ≤ n`, `(S_k, S_n)` is a
centered Gaussian pair with `Var(S_k) = k`, `Var(S_n) = n`, `Cov(S_k, S_n) = k`. -/
theorem partiel2627_pont_sol_q2_pair (h : Partiel2627PontModel P ξ) {n k : ℕ} (hk : k ≤ n) :
    HasGaussianLaw (fun ω => (partiel2627PontWalk ξ k ω, partiel2627PontWalk ξ n ω)) P ∧
      P[partiel2627PontWalk ξ k] = 0 ∧ P[partiel2627PontWalk ξ n] = 0 ∧
      Var[partiel2627PontWalk ξ k; P] = k ∧ Var[partiel2627PontWalk ξ n; P] = n ∧
      cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ n; P] = k := by
  refine ⟨?_, h.walk_mean k, h.walk_mean n, ?_, ?_, ?_⟩
  · have hg := h.walk_image_gaussian n
      ((LinearMap.proj (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))).prod
        (LinearMap.proj (Fin.last n)))
    convert hg using 1
    funext ω
    simp
  · rw [← covariance_self (h.walk_measurable k).aemeasurable, h.walk_cov]; simp
  · rw [← covariance_self (h.walk_measurable n).aemeasurable, h.walk_cov]; simp
  · rw [h.walk_cov]; simp [hk]

/-! ### The bridge `B_k = S_k - (k/n) S_n` -/

lemma Partiel2627PontModel.bridge_measurable (h : Partiel2627PontModel P ξ) (n k : ℕ) :
    Measurable (partiel2627PontBridge ξ n k) :=
  (h.walk_measurable k).sub ((h.walk_measurable n).const_mul _)

lemma Partiel2627PontModel.bridge_vector_measurable (h : Partiel2627PontModel P ξ) (n : ℕ) :
    Measurable (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω) :=
  measurable_pi_iff.mpr (fun k => h.bridge_measurable n k)

lemma Partiel2627PontModel.bridge_memLp (h : Partiel2627PontModel P ξ) (n k : ℕ) :
    MemLp (partiel2627PontBridge ξ n k) 2 P :=
  (h.walk_memLp k).sub ((h.walk_memLp n).const_mul _)

lemma Partiel2627PontModel.bridge_mean (h : Partiel2627PontModel P ξ) (n k : ℕ) :
    P[partiel2627PontBridge ξ n k] = 0 := by
  unfold partiel2627PontBridge
  rw [integral_sub (h.walk_gaussian k).integrable
    ((h.walk_gaussian n).integrable.const_mul _), integral_const_mul,
    h.walk_mean, h.walk_mean]
  simp

/-- The linear map `(s_0, …, s_n) ↦ ((s_k - (k/n) s_n)_k, y(s_n))`. -/
def partiel2627PontBridgeMap (n : ℕ) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (y : ℝ →ₗ[ℝ] G) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) × G :=
  (LinearMap.pi fun k : Fin (n + 1) =>
      LinearMap.proj k - ((k : ℕ) / (n : ℝ)) • LinearMap.proj (Fin.last n)).prod
    (y ∘ₗ LinearMap.proj (Fin.last n))

lemma Partiel2627PontModel.bridge_pair_gaussian_aux (h : Partiel2627PontModel P ξ) (n : ℕ)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    (y : ℝ →ₗ[ℝ] G) :
    HasGaussianLaw (fun ω => ((fun k : Fin (n + 1) => partiel2627PontBridge ξ n k ω),
      y (partiel2627PontWalk ξ n ω))) P := by
  have hg := h.walk_image_gaussian n (partiel2627PontBridgeMap n y)
  convert hg using 1
  funext ω
  ext k
  · simp [partiel2627PontBridgeMap, partiel2627PontBridge]
  · simp [partiel2627PontBridgeMap]

/-- `Cov(B_k, S_n) = Cov(S_k, S_n) - (k/n) Var(S_n) = k - k = 0` (l. 403–406). -/
lemma Partiel2627PontModel.bridge_cov_walk (h : Partiel2627PontModel P ξ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) :
    cov[partiel2627PontBridge ξ n k, partiel2627PontWalk ξ n; P] =
        cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ n; P] -
          (k / n : ℝ) * Var[partiel2627PontWalk ξ n; P] ∧
      cov[partiel2627PontBridge ξ n k, partiel2627PontWalk ξ n; P] = 0 := by
  have := h.isProbabilityMeasure
  have h1 : cov[partiel2627PontBridge ξ n k, partiel2627PontWalk ξ n; P] =
      cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ n; P] -
        (k / n : ℝ) * Var[partiel2627PontWalk ξ n; P] := by
    unfold partiel2627PontBridge
    rw [covariance_fun_sub_left (h.walk_memLp k) ((h.walk_memLp n).const_mul _) (h.walk_memLp n),
      covariance_const_mul_left, covariance_self (h.walk_measurable n).aemeasurable]
  refine ⟨h1, ?_⟩
  rw [h1, ← covariance_self (h.walk_measurable n).aemeasurable, h.walk_cov, h.walk_cov]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [min_self, min_eq_left hk]
  field_simp
  ring

/-- `Cov(B_k, B_ℓ) = min(k,ℓ) - kℓ/n` for `0 ≤ k, ℓ ≤ n` (l. 409–410). -/
theorem Partiel2627PontModel.bridge_cov (h : Partiel2627PontModel P ξ) {n k l : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hl : l ≤ n) :
    cov[partiel2627PontBridge ξ n k, partiel2627PontBridge ξ n l; P] =
      (min k l : ℕ) - (k * l : ℝ) / n := by
  have := h.isProbabilityMeasure
  unfold partiel2627PontBridge
  have hZ : MemLp (fun ω => partiel2627PontWalk ξ l ω - (l / n : ℝ) * partiel2627PontWalk ξ n ω)
      2 P := (h.walk_memLp l).sub ((h.walk_memLp n).const_mul _)
  rw [covariance_fun_sub_left (h.walk_memLp k) ((h.walk_memLp n).const_mul _) hZ,
    covariance_fun_sub_right (h.walk_memLp k) (h.walk_memLp l) ((h.walk_memLp n).const_mul _),
    covariance_fun_sub_right ((h.walk_memLp n).const_mul _) (h.walk_memLp l)
      ((h.walk_memLp n).const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, h.walk_cov, h.walk_cov, h.walk_cov, h.walk_cov]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [min_self, min_eq_left hk, min_eq_right hl]
  field_simp
  ring

/-! ### Question 3 (l. 107–109) and its solution (l. 401–410) -/

/-- **Solution of question 3**, first step (l. 401–406): `(B_0, …, B_n, S_n)` is a centered
Gaussian vector and `Cov(B_k, S_n) = Cov(S_k, S_n) - (k/n) Var(S_n) = 0` for all `k ≤ n`. -/
theorem partiel2627_pont_sol_q3_gaussian_uncorrelated (h : Partiel2627PontModel P ξ) {n : ℕ}
    (hn : 1 ≤ n) :
    HasGaussianLaw (fun ω => ((fun k : Fin (n + 1) => partiel2627PontBridge ξ n k ω),
      partiel2627PontWalk ξ n ω)) P ∧
      (∀ k : ℕ, P[partiel2627PontBridge ξ n k] = 0) ∧ P[partiel2627PontWalk ξ n] = 0 ∧
      ∀ k : ℕ, k ≤ n →
        cov[partiel2627PontBridge ξ n k, partiel2627PontWalk ξ n; P] =
            cov[partiel2627PontWalk ξ k, partiel2627PontWalk ξ n; P] -
              (k / n : ℝ) * Var[partiel2627PontWalk ξ n; P] ∧
          cov[partiel2627PontBridge ξ n k, partiel2627PontWalk ξ n; P] = 0 :=
  ⟨h.bridge_pair_gaussian_aux n LinearMap.id, h.bridge_mean n, h.walk_mean n,
    fun _ hk => h.bridge_cov_walk hn hk⟩

/-- **Question 3a** (l. 107–108), with the solution's argument (l. 408–409: uncorrelated
sub-vectors of a Gaussian vector are independent, the project endpoint
`ProSto.Gaussian.gaussian_pair_indep_iff_coordinate_covariance_zero`):
`(B_0, …, B_n)` is independent of `S_n`. -/
theorem partiel2627_pont_q3_indep (h : Partiel2627PontModel P ξ) {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω)
      (partiel2627PontWalk ξ n) P := by
  have hpair := h.bridge_pair_gaussian_aux n
    (LinearMap.pi fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hind := (ProSto.Gaussian.gaussian_pair_indep_iff_coordinate_covariance_zero
    (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω)
    (fun ω (_ : Unit) => partiel2627PontWalk ξ n ω) hpair).2
    (fun k _ => (h.bridge_cov_walk hn (Nat.lt_succ_iff.mp k.isLt)).2)
  exact hind.comp measurable_id (measurable_pi_apply ())

/-- **Question 3b** (l. 108–109) with the answer of the solution (l. 409–410):
`Cov(B_k, B_ℓ) = min(k,ℓ) - kℓ/n` for `0 ≤ k, ℓ ≤ n`. -/
theorem partiel2627_pont_q3_cov (h : Partiel2627PontModel P ξ) {n k l : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hl : l ≤ n) :
    cov[partiel2627PontBridge ξ n k, partiel2627PontBridge ξ n l; P] =
      (min k l : ℕ) - (k * l : ℝ) / n :=
  h.bridge_cov hn hk hl

/-! ### Question 2 (l. 106) and its solution (l. 392–399) -/

/-- The variance `k - k²/n` of the conditional law is nonnegative for `0 ≤ k ≤ n`. -/
lemma partiel2627_pont_condVar_nonneg {n k : ℕ} (hk : k ≤ n) :
    0 ≤ (k : ℝ) - (k : ℝ) ^ 2 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hk; simp [hk]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    rw [sub_nonneg, div_le_iff₀ hn', pow_two]
    exact mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg k)

/-- `B_k ~ 𝒩(0, k - k²/n)`. -/
lemma Partiel2627PontModel.bridge_law (h : Partiel2627PontModel P ξ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) :
    P.map (partiel2627PontBridge ξ n k) =
      gaussianReal 0 (Real.toNNReal ((k : ℝ) - (k : ℝ) ^ 2 / n)) := by
  have := h.isProbabilityMeasure
  have hg : HasGaussianLaw (partiel2627PontBridge ξ n k) P :=
    (h.bridge_pair_gaussian_aux n LinearMap.id).fst.eval (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))
  rw [hg.map_eq_gaussianReal, h.bridge_mean, ← covariance_self (h.bridge_measurable n k).aemeasurable,
    h.bridge_cov hn hk hk, min_self]
  congr 2
  ring

/-- **Question 2** (l. 106) with the answer of the solution (l. 392–399): for `n ≥ 1`,
`0 ≤ k ≤ n`, the kernel `x ↦ 𝒩((k/n) x, k - k²/n)`, defined for every `x ∈ ℝ`, is a version
of the conditional law of `S_k` given `S_n` (the variance is `≥ 0`, so `toNNReal` does
not truncate). -/
theorem partiel2627_pont_q2 [IsProbabilityMeasure P] (h : Partiel2627PontModel P ξ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) :
    0 ≤ (k : ℝ) - (k : ℝ) ^ 2 / n ∧
      ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
        (∀ x : ℝ, κ x = gaussianReal ((k : ℝ) / n * x)
          (Real.toNNReal ((k : ℝ) - (k : ℝ) ^ 2 / n))) ∧
        condDistrib (partiel2627PontWalk ξ k) (partiel2627PontWalk ξ n) P
          =ᵐ[P.map (partiel2627PontWalk ξ n)] κ := by
  refine ⟨partiel2627_pont_condVar_nonneg hk, ?_⟩
  have hpred : Measurable (fun x : ℝ => (k : ℝ) / n * x) := by fun_prop
  have hR := h.bridge_measurable n k
  have : IsProbabilityMeasure (P.map (partiel2627PontBridge ξ n k)) :=
    Measure.isProbabilityMeasure_map_iff hR.aemeasurable |>.2 inferInstance
  refine ⟨ProSto.Gaussian.regressionShiftKernel _ hpred (P.map (partiel2627PontBridge ξ n k)),
    ?_, ?_, ?_⟩
  · unfold ProSto.Gaussian.regressionShiftKernel
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  · intro x
    rw [ProSto.Gaussian.regressionShiftKernel_apply, h.bridge_law hn hk,
      gaussianReal_map_const_add, zero_add]
  · have hind : IndepFun (partiel2627PontWalk ξ n) (partiel2627PontBridge ξ n k) P :=
      ((partiel2627_pont_q3_indep h hn).symm).comp measurable_id
        (measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))
    exact ProSto.Gaussian.condDistrib_eq_shiftKernel_of_independent_residual
      (partiel2627PontWalk ξ n) (partiel2627PontBridge ξ n k) (partiel2627PontWalk ξ k)
      (h.walk_measurable n) hR (h.walk_measurable k) _ hpred hind
      (fun ω => by simp [partiel2627PontBridge])

/-- **Solution of question 2**, extremities (l. 397–398): with the natural convention for a
zero variance, the formula gives the Dirac masses `δ_0` (`k = 0`) and `δ_x` (`k = n`). -/
theorem partiel2627_pont_q2_endpoints {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    gaussianReal (((0 : ℕ) : ℝ) / n * x) (Real.toNNReal (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) ^ 2 / n))
        = Measure.dirac 0 ∧
      gaussianReal ((n : ℝ) / n * x) (Real.toNNReal ((n : ℝ) - (n : ℝ) ^ 2 / n))
        = Measure.dirac x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · simp [gaussianReal_zero_var]
  · have h1 : (n : ℝ) - (n : ℝ) ^ 2 / n = 0 := by field_simp; ring
    rw [h1, div_self hn', one_mul, Real.toNNReal_zero, gaussianReal_zero_var]

/-! ### Question 4 (l. 110–112) and its solution (l. 411–422) -/

/-- The bridge starts at `0` and ends at `0`: `B_0 = 0`, `B_n = 0` (n ≥ 1). -/
theorem partiel2627_pont_bridge_endpoints (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    partiel2627PontBridge ξ n 0 ω = 0 ∧ partiel2627PontBridge ξ n n ω = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [partiel2627PontBridge, partiel2627_pont_walk_zero, div_self hn']

/-- `S_k = B_k + (k/n) S_n` identically (l. 411–412). -/
theorem partiel2627_pont_walk_eq_bridge_add (ξ : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    partiel2627PontWalk ξ k ω = partiel2627PontBridge ξ n k ω + (k / n : ℝ) *
      partiel2627PontWalk ξ n ω := by
  simp [partiel2627PontBridge]

/-- **Question 4** (l. 110–112) and its solution (l. 411–422): for `n ≥ 1`, the kernel
`x ↦ Loi((B_k + (k/n) x)_{0 ≤ k ≤ n})`, defined for every `x ∈ ℝ`, is a version of the
conditional law of `(S_0, …, S_n)` given `S_n`; for every `x`, this law is carried by the
paths starting at `0` and ending at `x` (the bridge, l. 421–422). -/
theorem partiel2627_pont_q4 [IsProbabilityMeasure P] (h : Partiel2627PontModel P ξ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ κ : Kernel ℝ (Fin (n + 1) → ℝ), IsMarkovKernel κ ∧
      (∀ x : ℝ, κ x = P.map (fun ω (k : Fin (n + 1)) =>
        partiel2627PontBridge ξ n k ω + (k / n : ℝ) * x)) ∧
      condDistrib (fun ω (k : Fin (n + 1)) => partiel2627PontWalk ξ k ω)
        (partiel2627PontWalk ξ n) P =ᵐ[P.map (partiel2627PontWalk ξ n)] κ ∧
      ∀ x : ℝ, ∀ᵐ v ∂(κ x), v 0 = 0 ∧ v (Fin.last n) = x := by
  let pred : ℝ → Fin (n + 1) → ℝ := fun x k => (k / n : ℝ) * x
  have hpred : Measurable pred := measurable_pi_iff.mpr (fun k => by fun_prop)
  have hR := h.bridge_vector_measurable n
  have : IsProbabilityMeasure
      (P.map (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω)) :=
    Measure.isProbabilityMeasure_map_iff hR.aemeasurable |>.2 inferInstance
  have hκ : ∀ x : ℝ, ProSto.Gaussian.regressionShiftKernel pred hpred
      (P.map (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω)) x =
      P.map (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω + (k / n : ℝ) * x) := by
    intro x
    rw [ProSto.Gaussian.regressionShiftKernel_apply, Measure.map_map (by fun_prop) hR]
    congr 1
    funext ω k
    simp only [Function.comp_apply, Pi.add_apply, pred]
    ring
  refine ⟨ProSto.Gaussian.regressionShiftKernel pred hpred
    (P.map (fun ω (k : Fin (n + 1)) => partiel2627PontBridge ξ n k ω)), ?_, hκ, ?_, ?_⟩
  · unfold ProSto.Gaussian.regressionShiftKernel
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  · refine ProSto.Gaussian.condDistrib_eq_shiftKernel_of_independent_residual
      (partiel2627PontWalk ξ n) _ _ (h.walk_measurable n) hR
      (measurable_pi_iff.mpr (fun k => h.walk_measurable k)) pred hpred
      (partiel2627_pont_q3_indep h hn).symm (fun ω => ?_)
    funext k
    simp only [Pi.add_apply, pred]
    rw [partiel2627_pont_walk_eq_bridge_add ξ n k ω]
    ring
  · intro x
    have hmeas : Measurable (fun ω (k : Fin (n + 1)) =>
        partiel2627PontBridge ξ n k ω + (k / n : ℝ) * x) :=
      measurable_pi_iff.mpr (fun k => (h.bridge_measurable n k).add_const _)
    have hset : MeasurableSet {v : Fin (n + 1) → ℝ | v 0 = 0 ∧ v (Fin.last n) = x} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply (Fin.last n)) measurable_const)
    rw [hκ]
    refine (ae_map_iff hmeas.aemeasurable hset).2 (ae_of_all _ (fun ω => ?_))
    obtain ⟨h0, hn0⟩ := partiel2627_pont_bridge_endpoints ξ hn ω
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine ⟨?_, ?_⟩
    · simpa using h0
    · simp [hn0, div_self hn']

end Model

end ProSto.Exams
