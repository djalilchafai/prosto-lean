import ProSto.Brownian.MBSLLNGridDoobBound
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Finite ordered time sets for the source's continuous Doob argument.
Only the proved finite-horizon martingale Doob inequality is invoked. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)

def sourceWienerSampleFiltration (t : ℕ → ℝ≥0) (ht : Monotone t) : Filtration ℕ mΩ where
  seq n := ℱ (t n)
  mono' _ _ h := ℱ.mono (ht h)
  le' n := ℱ.le (t n)

include hM in
theorem sourceWiener_sample_martingale (t : ℕ → ℝ≥0) (ht : Monotone t) :
    Martingale (fun n => M (t n)) (sourceWienerSampleFiltration ℱ t ht) P := by
  exact ⟨fun n => hM.stronglyMeasurable (t n),fun i j hij => hM.condExp_ae_eq (ht hij)⟩

/- Any finite set of times in [0,T] embeds into an increasing finite grid
ending at T; the extra terminal point does not alter the desired bound. -/
include hM in
theorem sourceWiener_finite_time_doob (T : ℝ≥0) (F : Finset ℝ≥0)
    (hF : ∀ t ∈ F,t ≤ T) (h2 : ∀ t,MemLp (M t) 2 P) :
    ∫⁻ ω,⨆ t : F,ENNReal.ofReal ((M t ω)^2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω,(M T ω)^2 ∂P) := by
  classical
  let G := insert T F
  have hG : G.Nonempty := ⟨T,Finset.mem_insert_self _ _⟩
  have hc : 0 < G.card := Finset.card_pos.mpr hG
  let N := G.card-1
  let e := G.orderEmbOfFin rfl
  let t : ℕ → ℝ≥0 := fun n => if hn : n < G.card then e ⟨n,hn⟩ else T
  have hall : ∀ u ∈ G,u ≤ T := by intro u hu; rcases Finset.mem_insert.mp hu with rfl|hu;exact le_rfl;exact hF u hu
  have ht : Monotone t := by
    intro i j hij
    by_cases hi : i < G.card
    · by_cases hj : j < G.card
      · simpa only [t,dite_eq_left hi,dite_eq_left hj] using e.monotone (show (⟨i,hi⟩ : Fin G.card) ≤ ⟨j,hj⟩ from hij)
      · simp only [t,dite_eq_left hi,dite_eq_right hj]
        exact hall _ (G.orderEmbOfFin_mem rfl _)
    · have hj : ¬j < G.card := fun h => hi (lt_of_le_of_lt hij h)
      simp only [t,dite_eq_right hi,dite_eq_right hj]
      exact le_rfl
  have hmax : G.max' hG = T := le_antisymm (hall _ (G.max'_mem hG))
    (Finset.le_max' _ T (Finset.mem_insert_self _ _))
  have hNt : t N = T := by
    have hn : N < G.card := by dsimp [N];omega
    simp only [t,dite_eq_left hn]
    exact (Finset.orderEmbOfFin_last rfl hc).trans hmax
  let D := ProSto.Martingales.doobFiniteMaximum (fun n ω => |M (t n) ω|) N
  have hd := finite_grid_doob_l2_bound P (sourceWienerSampleFiltration ℱ t ht)
    (fun n => M (t n)) (sourceWiener_sample_martingale P ℱ M hM t ht) N
    (by rw [hNt];exact (h2 T).integrable_sq)
  rw [hNt] at hd
  have hDom : ∀ ω, (⨆ u : F,ENNReal.ofReal ((M u ω)^2)) ≤ ENNReal.ofReal ((D ω)^2) := by
    intro ω
    apply iSup_le
    intro u
    have huG : (u : ℝ≥0) ∈ G := Finset.mem_insert_of_mem u.prop
    have huRange : (u : ℝ≥0) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin];exact huG
    obtain ⟨k,hk⟩ := huRange
    have hkn : (k : ℕ) ≤ N := by dsimp [N];omega
    have htk : t k=u := by simp only [t,dite_eq_left k.isLt];exact hk
    have hle : |M u ω| ≤ D ω := by
      rw [← htk]
      have hle (n k : ℕ) (hk : k ≤ n) : |M (t k) ω| ≤ ProSto.Martingales.doobFiniteMaximum (fun j ω => |M (t j) ω|) n ω := by
        induction n with
        | zero =>
            have he : k=0 := by omega
            subst k
            exact le_rfl
        | succ n ih =>
          by_cases he : k=n+1
          · subst k;exact le_max_right _ _
          · exact (ih (by omega)).trans (le_max_left _ _)
      exact hle N k hkn
    apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_nonneg (M u ω),sq_abs (M u ω)]
  have hD2 : MemLp D 2 P := by
    have hh (n : ℕ) : MemLp (ProSto.Martingales.doobFiniteMaximum (fun j ω => |M (t j) ω|) n) 2 P := by
      induction n with
      | zero => exact (h2 (t 0)).norm
      | succ n ih => exact ih.sup (h2 (t (n+1))).norm
    exact hh N
  have hDint : Integrable (fun ω => (D ω)^2) P := hD2.integrable_sq
  calc
    _ ≤ ∫⁻ ω,ENNReal.ofReal ((D ω)^2) ∂P := lintegral_mono hDom
    _ = ENNReal.ofReal (∫ ω,(D ω)^2 ∂P) := (ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun ω => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hd

end ProSto.Brownian
