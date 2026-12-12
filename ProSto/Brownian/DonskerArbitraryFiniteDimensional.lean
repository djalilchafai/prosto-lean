import ProSto.Brownian.DonskerFiniteDimensional
import Mathlib.Data.Finset.Sort

/-! Finite-dimensional convergence at arbitrary finite observation lists,
including repetitions and zero. This is derived by sorting the actual times
and applying the already proved printed ordered-time TLC conclusion. -/
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def donskerPrependZero {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cases 0 x

theorem donskerPrependZero_continuous (n : ℕ) : Continuous (@donskerPrependZero n) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_apply i

theorem donskerPrependZero_schedule {n : ℕ} (f : ℝ≥0 → ℝ) (hf : f 0=0)
    (u : Fin (n+1) → ℝ≥0) (hu : u 0=0) :
    donskerPrependZero (fun i : Fin n => f (u i.succ)) = fun i => f (u i) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [donskerPrependZero, Fin.cases_zero, hu, hf]
  | succ i => rfl

theorem donsker_arbitrary_finite_dimensional_limit {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P])
    (Q : Measure Ω') [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω' → ℝ)
    (hB : IsBrownianReal B Q) (hBm : ∀ t, Measurable (B t)) (t : ι → ℝ≥0) :
    TendstoInDistribution
      (fun n ω => toLp 2 (fun i => donskerWalk X (Var[X 0; P]) n (t i) ω))
      atTop (fun ω => toLp 2 (fun i => B (t i) ω)) (fun _ => P) Q := by
  classical
  let S : Finset ℝ≥0 := insert 0 (Finset.univ.image t)
  have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e : Fin (k+1) ≃o S := S.orderIsoOfFin hk
  let u : Fin (k+1) → ℝ≥0 := fun i => (e i).val
  have hu : StrictMono u := fun i j hij => e.strictMono hij
  have hu0 : u 0=0 := by
    have hh := hu.monotone (Fin.zero_le (e.symm ⟨0,Finset.mem_insert_self _ _⟩))
    simpa only [u,e.apply_symm_apply,zero_le,nonpos_iff_eq_zero] using hh
  have ht (i : ι) : t i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  let r : ι → Fin (k+1) := fun i => e.symm ⟨t i,ht i⟩
  let G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ ι :=
    fun z => toLp 2 (fun i => donskerPrependZero z.ofLp (r i))
  have hG : Continuous G := (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
    ((continuous_pi (fun i => continuous_apply (r i))).comp
      ((donskerPrependZero_continuous k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ))))
  have hs := (donsker_finite_dimensional_limit P X hm hi heq hL2 hc hv Q B hB hBm u hu hu0).continuous_comp hG
  apply TendstoInDistribution.congr (h := hs)
  · intro n
    filter_upwards [] with ω
    ext i
    change donskerPrependZero (fun j : Fin k => donskerWalk X (Var[X 0; P]) n (u j.succ) ω) (r i) = _
    rw [donskerPrependZero_schedule (fun s => donskerWalk X (Var[X 0; P]) n s ω)
      (donskerWalk_time_zero X _ n ω) u hu0]
    simp only [r,u,e.apply_symm_apply]
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
    ext i
    change donskerPrependZero (fun j : Fin k => B (u j.succ) ω) (r i) = _
    rw [donskerPrependZero_schedule (fun s => B s ω) hz u hu0]
    simp only [r,u,e.apply_symm_apply]

end ProSto.Brownian
