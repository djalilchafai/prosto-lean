import ProSto.Markov.SourceMarkovK1Repairs
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Autoregressive processes are Markov chains

Source: `ch-gaussiennes.tex` v2, example "Processus auto-régressif gaussien",
lines 863–886, last sentence (lines 882–885): "Les processus auto-régressifs,
gaussiens ou pas, ... constituent des exemples naturels de chaînes de Markov
(martingale seulement si `θ = 1`)." The martingale parenthesis is the existing
endpoint `ProSto.Gaussian.centeredAR_martingale_iff_coefficient_one`.

The state space is `ℝ`, which is not countable, so the chapter-Markov
definition `df:markov` (countable `E`, `ch-markov.tex` 105–137) does not apply
literally. We formalize the Markov property in its conditional-law form
`Loi(X_{n+1} | X_n, …, X_0) = Loi(X_{n+1} | X_n)` (the second display of
`df:markov`) with an explicit homogeneous transition kernel
`P(x, ·) = Loi(θx + ε)`:

* the joint law of the history `(X_0,…,X_n)` and `X_{n+1}` is
  `Loi(X_0,…,X_n) ⊗ P(x_n, ·)`, and the joint law of `(X_n, X_{n+1})` is
  `Loi(X_n) ⊗ P`;
* hence (Mathlib's `condDistrib`) `Loi(X_{n+1} | X_0,…,X_n) = P(X_n, ·)` and
  `Loi(X_{n+1} | X_n) = P(X_n, ·)` almost surely, with `P` independent of `n`.

Hypotheses ("gaussiens ou pas"): `X_0` arbitrary real random variable, the
innovations `(ε_{n+1})` independent, identically distributed with an arbitrary
law `ν`, independent of `X_0`, and `X_{n+1} = θ X_n + ε_{n+1}`; `θ` arbitrary
(the source's `θ ≠ 0` is not needed). The Gaussian AR(1) of the example
(`ε_n` i.i.d. `𝒩(0,1)`, `X_0 = ε_0`) is the corollary
`census_gaussian_ar_markov_chain`, with kernel `P(x,·) = 𝒩(θx, 1)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section
namespace ProSto.Markov

/-- The AR(1) transition kernel `x ↦ Loi(θx + ε)`, `ε ∼ ν`. -/
def censusARKernel (θ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Kernel ℝ ℝ where
  toFun x := ν.map (fun e => θ * x + e)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hg : Measurable (fun p : ℝ × ℝ => θ * p.1 + p.2) := by fun_prop
    have h := measurable_measure_prodMk_left (ν := ν) (hg hs)
    convert h using 1
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl

theorem censusARKernel_apply (θ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    censusARKernel θ ν x = ν.map (fun e => θ * x + e) := rfl

instance (θ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (censusARKernel θ ν) :=
  ⟨fun x => by rw [censusARKernel_apply]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- The history vector `(X_0, …, X_n)`. -/
def censusARHistory {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin (n + 1) → ℝ :=
  fun i => X i ω

/-- Core computation: if `Z ⊥ e` and `e ∼ ν`, then the law of
`(Z, θ φ(Z) + e)` is `Loi(Z) ⊗ P(φ(·), ·)`. -/
theorem census_ar_joint_law {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Z : Ω → H) (e : Ω → ℝ) (φ : H → ℝ) (hZ : Measurable Z) (he : Measurable e)
    (hφ : Measurable φ) (hind : IndepFun Z e P) (hν : P.map e = ν) :
    P.map (fun ω => (Z ω, θ * φ (Z ω) + e ω)) =
      P.map Z ⊗ₘ (censusARKernel θ ν).comap φ hφ := by
  have hprod : P.map (fun ω => (Z ω, e ω)) = (P.map Z).prod ν := by
    rw [← hν]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable he.aemeasurable).mp hind
  let F : H × ℝ → H × ℝ := fun p => (p.1, θ * φ p.1 + p.2)
  have hF : Measurable F := measurable_fst.prodMk
    ((measurable_const.mul (hφ.comp measurable_fst)).add measurable_snd)
  have hmap : P.map (fun ω => (Z ω, θ * φ (Z ω) + e ω)) =
      (P.map (fun ω => (Z ω, e ω))).map F := by
    rw [Measure.map_map hF (hZ.prodMk he)]
    rfl
  rw [hmap, hprod]
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.compProd_apply hs]
  refine lintegral_congr fun h => ?_
  rw [Kernel.comap_apply, censusARKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- **AR processes are Markov chains** (lines 882–885), general innovations.
For every `n`: the joint laws factor through the homogeneous kernel
`P(x,·) = Loi(θx + ε)`, and
`Loi(X_{n+1} | X_0,…,X_n) = P(X_n, ·) = Loi(X_{n+1} | X_n)` a.s. -/
theorem census_ar_markov_chain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (X ε : ℕ → Ω → ℝ)
    (hX0 : Measurable (X 0)) (hε : ∀ n, Measurable (ε (n + 1)))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hlaw : ∀ n, P.map (ε (n + 1)) = ν)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P)
    (hrec : ∀ n ω, X (n + 1) ω = θ * X n ω + ε (n + 1) ω) (n : ℕ) :
    P.map (fun ω => (censusARHistory X n ω, X (n + 1) ω)) =
        P.map (censusARHistory X n) ⊗ₘ
          (censusARKernel θ ν).comap (fun h => h (Fin.last n)) (measurable_pi_apply _) ∧
      P.map (fun ω => (X n ω, X (n + 1) ω)) = P.map (X n) ⊗ₘ censusARKernel θ ν ∧
      condDistrib (X (n + 1)) (censusARHistory X n) P =ᵐ[P.map (censusARHistory X n)]
        (censusARKernel θ ν).comap (fun h => h (Fin.last n)) (measurable_pi_apply _) ∧
      condDistrib (X (n + 1)) (X n) P =ᵐ[P.map (X n)] censusARKernel θ ν := by
  let g : ℕ → ℝ × ℝ → ℝ := fun _ p => θ * p.1 + p.2
  have hg : ∀ k, Measurable (g k) := fun _ => by fun_prop
  have hrec' : ∀ k ω, X (k + 1) ω = g k (X k ω, ε (k + 1) ω) := hrec
  have hXm : ∀ k, Measurable (X k) := by
    intro k
    induction k with
    | zero => exact hX0
    | succ k ih =>
      have : X (k + 1) = fun ω => θ * X k ω + ε (k + 1) ω := funext (hrec k)
      rw [this]; exact (measurable_const.mul ih).add (hε k)
  have hH : Measurable (censusARHistory X n) := measurable_pi_iff.mpr fun i => hXm i
  have hindH : IndepFun (censusARHistory X n) (ε (n + 1)) P :=
    source_random_recursion_history_indep P X ε g hX0 hg hε hrec' hiid h0 n
  have hindX : IndepFun (X n) (ε (n + 1)) P :=
    hindH.comp (measurable_pi_apply (Fin.last n)) measurable_id
  have j1 : P.map (fun ω => (censusARHistory X n ω, X (n + 1) ω)) =
      P.map (censusARHistory X n) ⊗ₘ
        (censusARKernel θ ν).comap (fun h => h (Fin.last n)) (measurable_pi_apply _) := by
    have e : (fun ω => (censusARHistory X n ω, X (n + 1) ω)) =
        fun ω => (censusARHistory X n ω,
          θ * (fun h : Fin (n + 1) → ℝ => h (Fin.last n)) (censusARHistory X n ω) +
            ε (n + 1) ω) := by
      funext ω; simp [censusARHistory, hrec]
    rw [e]
    exact census_ar_joint_law P θ ν (censusARHistory X n) (ε (n + 1))
      (fun h : Fin (n + 1) → ℝ => h (Fin.last n)) hH (hε n) (measurable_pi_apply _) hindH (hlaw n)
  have j2 : P.map (fun ω => (X n ω, X (n + 1) ω)) = P.map (X n) ⊗ₘ censusARKernel θ ν := by
    have h := census_ar_joint_law P θ ν (X n) (ε (n + 1)) id (hXm n) (hε n)
      measurable_id hindX (hlaw n)
    rw [Kernel.comap_id] at h
    have e : (fun ω => (X n ω, X (n + 1) ω)) =
        fun ω => (X n ω, θ * id (X n ω) + ε (n + 1) ω) := by
      funext ω; simp [hrec]
    rw [e]
    exact h
  refine ⟨j1, j2, ?_, ?_⟩
  · exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hH (hXm (n + 1)) j1
  · exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hXm n) (hXm (n + 1)) j2

/-- The Gaussian AR(1) of the example (lines 864–868): `ε_n` i.i.d.
`𝒩(0,1)`, `X_0 = ε_0`, `X_{n+1} = θX_n + ε_{n+1}`. It is a Markov chain with
homogeneous kernel `P(x,·) = 𝒩(θx, 1)`. -/
theorem census_gaussian_ar_markov_chain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (X ε : ℕ → Ω → ℝ)
    (hε : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (hlaw : ∀ n, P.map (ε n) = gaussianReal 0 1)
    (h0 : X 0 = ε 0) (hrec : ∀ n ω, X (n + 1) ω = θ * X n ω + ε (n + 1) ω) (n : ℕ) :
    (∀ x, censusARKernel θ (gaussianReal 0 1) x = gaussianReal (θ * x) 1) ∧
    P.map (fun ω => (censusARHistory X n ω, X (n + 1) ω)) =
        P.map (censusARHistory X n) ⊗ₘ
          (censusARKernel θ (gaussianReal 0 1)).comap (fun h => h (Fin.last n))
            (measurable_pi_apply _) ∧
      P.map (fun ω => (X n ω, X (n + 1) ω)) =
        P.map (X n) ⊗ₘ censusARKernel θ (gaussianReal 0 1) ∧
      condDistrib (X (n + 1)) (censusARHistory X n) P =ᵐ[P.map (censusARHistory X n)]
        (censusARKernel θ (gaussianReal 0 1)).comap (fun h => h (Fin.last n))
          (measurable_pi_apply _) ∧
      condDistrib (X (n + 1)) (X n) P =ᵐ[P.map (X n)] censusARKernel θ (gaussianReal 0 1) := by
  obtain ⟨hiid, hX0ind⟩ := k1_uniform_tail_indep P ε hε hi
  have hk : ∀ x, censusARKernel θ (gaussianReal 0 1) x = gaussianReal (θ * x) 1 := by
    intro x
    rw [censusARKernel_apply, gaussianReal_map_const_add]
    simp
  refine ⟨hk, census_ar_markov_chain P θ X ε (h0 ▸ hε 0) (fun n => hε (n + 1)) hiid
    (gaussianReal 0 1) (fun n => hlaw (n + 1)) (h0 ▸ hX0ind) hrec n⟩

end ProSto.Markov
