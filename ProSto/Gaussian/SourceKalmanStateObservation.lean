import ProSto.Gaussian.SourceGaussianARInnovationRecursion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi

/-! The scalar Gaussian Kalman model and its joint finite observation and
state vectors, from the 2024–25 midterm. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

def kalmanExamObservation {Ω : Type*} (a : ℝ) (V W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gaussianARFromInnovations a W n ω + V n ω

/-- The given noises determine the state and its observation pointwise.
Every process satisfying the recursions almost surely is indistinguishable
from this solution on the original space. -/
theorem kalman_exam_state_observation_model {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : ℝ) (V W : ℕ → Ω → ℝ) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    X 0=W 0 ∧ (∀ n ω, X (n+1) ω = a*X n ω + W (n+1) ω) ∧
      (∀ n ω, Y n ω=X n ω + V n ω) ∧
      ∀ X' Y' : ℕ → Ω → ℝ, X' 0 =ᵐ[P] W 0 →
        (∀ n, ∀ᵐ ω ∂P, X' (n+1) ω = a*X' n ω+W (n+1) ω) →
        (∀ n, ∀ᵐ ω ∂P, Y' n ω=X' n ω+V n ω) →
        ∀ᵐ ω ∂P, ∀ n, X' n ω=X n ω ∧ Y' n ω=Y n ω := by
  intro X Y
  refine ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro X' Y' h0 hx hy
  filter_upwards [h0,ae_all_iff.mpr hx,ae_all_iff.mpr hy] with ω hω hxs hys
  have h (n : ℕ) : X' n ω=X n ω := by
    induction n with
    | zero => exact hω
    | succ n ih => rw [hxs,ih]; rfl
  exact fun n => ⟨h n,(hys n).trans (by rw [h n]; rfl)⟩

/-- A nonvacuous model of the complete independent innovation sequences,
including deterministic zero-variance noises. -/
theorem kalman_exam_noise_realization (τ σ : ℝ) :
    let M := gaussianReal 0 (τ^2).toNNReal
    let N := gaussianReal 0 (σ^2).toNNReal
    let P := (Measure.infinitePi (fun _ : ℕ => M)).prod (Measure.infinitePi (fun _ : ℕ => N))
    let V := fun n (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 n
    let W := fun n (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 n
    IsProbabilityMeasure P ∧ iIndepFun V P ∧ iIndepFun W P ∧
      IndepFun (fun ω n => V n ω) (fun ω n => W n ω) P ∧
      (∀ n, HasLaw (V n) M P) ∧ (∀ n, HasLaw (W n) N P) := by
  intro M N P V W
  have hV : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => M)) P := measurePreserving_fst.hasLaw
  have hW : HasLaw Prod.snd (Measure.infinitePi (fun _ : ℕ => N)) P := measurePreserving_snd.hasLaw
  have hv (n : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => M) n).hasLaw.comp hV
  have hw (n : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => N) n).hasLaw.comp hW
  exact ⟨inferInstance,(iIndepFun_iff_hasLaw_Pi_infinitePi hv measurable_fst.aemeasurable).mpr hV,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hw measurable_snd.aemeasurable).mpr hW,
    indepFun_prod measurable_id measurable_id,hv,hw⟩

/-- Every finite observed-state block is an actual linear image of the two
finite innovation blocks on the original space. The observation part
includes each observation's own independent measurement noise. -/
theorem kalman_exam_joint_state_observation_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W : ℕ → Ω → ℝ) (hVi : iIndepFun V P) (hWi : iIndepFun W P)
    (hind : IndepFun (fun ω n => V n ω) (fun ω n => W n ω) P)
    (hV : ∀ n, HasLaw (V n) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : ∀ n, HasLaw (W n) (gaussianReal 0 (σ^2).toNNReal) P) (n : ℕ) :
    let vec := fun ω => ((fun i : Fin (n+1) => V i.val ω),(fun i : Fin (n+1) => W i.val ω))
    let pair := fun ω => Sum.elim (fun i : Fin (n+1) => gaussianARFromInnovations a W i.val ω)
      (fun i : Fin (n+1) => kalmanExamObservation a V W i.val ω)
    HasGaussianLaw vec P ∧
      (∃ L : ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) →L[ℝ] ((Fin (n+1) ⊕ Fin (n+1)) → ℝ),
        ∀ ω, L (vec ω)=pair ω) ∧ HasGaussianLaw pair P := by
  intro vec pair
  let D := Fin (n+1) → ℝ
  let truncate := fun (f : ℕ → ℝ) (i : Fin (n+1)) => f i.val
  have ht : Measurable truncate := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hi := hind.comp ht ht
  have hv := iIndepFun.hasGaussianLaw (fun i : Fin (n+1) => (hV i.val).hasGaussianLaw) (hVi.precomp Fin.val_injective)
  have hw := iIndepFun.hasGaussianLaw (fun i : Fin (n+1) => (hW i.val).hasGaussianLaw) (hWi.precomp Fin.val_injective)
  have hvec : HasGaussianLaw vec P := hi.hasGaussianLaw hv hw
  let coord (k : ℕ) : D →L[ℝ] ℝ := if h : k < n+1 then ContinuousLinearMap.proj (⟨k,h⟩ : Fin (n+1)) else 0
  let state (k : ℕ) : D →L[ℝ] ℝ := k.rec (coord 0) (fun j S => a • S + coord (j+1))
  have hc (k : ℕ) (hk : k<n+1) (ω : Ω) : coord k (fun i => W i.val ω)=W k ω := by
    dsimp only [coord]
    rw [dif_pos hk]
    rfl
  have heval (k : ℕ) (hk : k<n+1) (ω : Ω) :
      state k (fun i => W i.val ω)=gaussianARFromInnovations a W k ω := by
    induction k with
    | zero => exact hc 0 (Nat.zero_lt_succ n) ω
    | succ k ih =>
      change (a • state k + coord (k+1)) (fun i => W i.val ω) = _
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      rw [hc _ hk,ih (by omega)]
      rfl
  let L (i : Fin (n+1)) : (D × D) →L[ℝ] ℝ := (state i.val).comp (ContinuousLinearMap.snd ℝ D D)
  let A : (D × D) →L[ℝ] ((Fin (n+1) ⊕ Fin (n+1)) → ℝ) :=
    ContinuousLinearMap.pi <| Sum.elim L (fun i => L i + (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ D D))
  have hA (ω : Ω) : A (vec ω) = pair ω := by
    funext i
    cases i with
    | inl i => exact heval i.val i.isLt ω
    | inr i =>
      change state i.val (fun j => W j.val ω)+V i.val ω = _
      rw [heval _ i.isLt]
      rfl
  exact ⟨hvec,⟨A,hA⟩,(hvec.map A).congr (Filter.Eventually.of_forall hA)⟩

/-- The same joint Gaussian conclusion holds for any supplied state and
observation versions satisfying the printed recursion almost surely. -/
theorem kalman_exam_original_joint_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W X Y : ℕ → Ω → ℝ) (hVi : iIndepFun V P) (hWi : iIndepFun W P)
    (hind : IndepFun (fun ω n => V n ω) (fun ω n => W n ω) P)
    (hV : ∀ n, HasLaw (V n) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : ∀ n, HasLaw (W n) (gaussianReal 0 (σ^2).toNNReal) P)
    (h0 : X 0 =ᵐ[P] W 0) (hx : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = a*X n ω+W (n+1) ω)
    (hy : ∀ n, ∀ᵐ ω ∂P, Y n ω = X n ω+V n ω) (n : ℕ) :
    HasGaussianLaw (fun ω => Sum.elim (fun i : Fin (n+1) => X i.val ω)
      (fun i : Fin (n+1) => Y i.val ω)) P := by
  apply (kalman_exam_joint_state_observation_gaussian P a τ σ V W hVi hWi hind hV hW n).2.2.congr
  filter_upwards [(kalman_exam_state_observation_model P a V W).2.2.2 X Y h0 hx hy] with ω h
  funext i
  cases i with
  | inl i => exact (h i.val).1.symm
  | inr i => exact (h i.val).2.symm

end ProSto.Gaussian
