import ProSto.Markov.SourcePrintedCycleCriterion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.MvPolynomial.Eval

/-! The off-diagonal entries freely parametrize the row-sum-one affine space.
The chart separates one triangle edge for the Fubini argument. -/
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace ProSto.Markov

abbrev ChartState (d : ℕ) := Fin (d + 4)
abbrev ChartRemainder (d : ℕ) := {p : ChartState d × ChartState d // p.1 ≠ p.2 ∧ p ≠ (0,1)}
abbrev ChartCoordinates (d : ℕ) := (ChartRemainder d → ℝ) × ℝ

private def freeEntry {d : ℕ} (w : ChartCoordinates d) (x y : ChartState d) : ℝ :=
  if same : x = y then 0 else if first : (x,y) = (0,1) then w.2 else w.1 ⟨(x,y),same,first⟩

def rowChart {d : ℕ} (w : ChartCoordinates d) (x y : ChartState d) : ℝ :=
  freeEntry w x y + if x = y then 1 - ∑ z, freeEntry w x z else 0

def rowPolytope (d : ℕ) : Set (ChartCoordinates d) := {w | ∀ x y, 0 ≤ rowChart w x y}

private lemma rowChart_continuous {d : ℕ} (x y : ChartState d) :
    Continuous (fun w : ChartCoordinates d => rowChart w x y) := by
  have free (u v : ChartState d) : Continuous (fun w : ChartCoordinates d => freeEntry w u v) := by
    unfold freeEntry
    split_ifs <;> fun_prop
  unfold rowChart
  split_ifs <;> fun_prop

theorem rowChart_stochastic_coordinates (d : ℕ) :
    (∀ (w : ChartCoordinates d) x, ∑ y, rowChart w x y = 1) ∧
    (∀ K : Matrix (ChartState d) (ChartState d) ℝ, (∀ x, ∑ y, K x y = 1) →
      ∃! w : ChartCoordinates d, ∀ x y, rowChart w x y = K x y) := by
  have rows (w : ChartCoordinates d) (x : ChartState d) : ∑ y, rowChart w x y = 1 := by
    simp [rowChart, Finset.sum_add_distrib]
  refine ⟨rows,?_⟩
  intro K hK
  let w : ChartCoordinates d := (fun j => K j.1.1 j.1.2, K 0 1)
  have off (x y : ChartState d) (hne : x ≠ y) : rowChart w x y = K x y := by
    by_cases h : (x,y) = (0,1)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [rowChart, freeEntry, w, hne]
    · simp [rowChart,freeEntry,w,h,hne]
  have diag (x : ChartState d) : rowChart w x x = K x x := by
    have h := (rows w x).trans (hK x).symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add _ (fun y => K x y) (Finset.mem_univ x)] at h
    have h' : ∑ y ∈ Finset.univ.erase x, rowChart w x y = ∑ y ∈ Finset.univ.erase x, K x y :=
      Finset.sum_congr rfl fun y hy => off x y (Finset.ne_of_mem_erase hy).symm
    linarith
  refine ⟨w, fun x y => if h : x=y then h ▸ diag x else off x y h, ?_⟩
  intro v hv
  apply Prod.ext
  · funext j
    simpa [rowChart,freeEntry,w,j.2.1,j.2.2] using hv j.1.1 j.1.2
  · simpa [rowChart,freeEntry,w,show (0 : ChartState d) ≠ 1 by exact zero_ne_one] using hv 0 1

private lemma triangle_slice_null {J : Type*} [Fintype J] (a b c e f : J) :
    volume {w : (J → ℝ) × ℝ | w.2 * w.1 a * w.1 b = w.1 c * w.1 e * w.1 f} = 0 := by
  let S := {w : (J → ℝ) × ℝ | w.2 * w.1 a * w.1 b = w.1 c * w.1 e * w.1 f}
  have cl : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  apply Measure.measure_prod_null_of_ae_null cl.measurableSet
  filter_upwards [Measure.ae_eval_ne (fun _ : J => (volume : Measure ℝ)) a 0,
    Measure.ae_eval_ne (fun _ : J => (volume : Measure ℝ)) b 0] with v ha hb
  apply measure_mono_null (t := {v c * v e * v f / (v a * v b)}) _ (measure_singleton _)
  intro x h
  change x = _
  exact (eq_div_iff (mul_ne_zero ha hb)).mpr (by simpa [S,mul_assoc] using h)

private lemma relative_closed_null {V : Type*} [TopologicalSpace V] {D H : Set V}
    (denseInterior : D ⊆ closure (interior D)) (closedH : IsClosed H) (emptyH : interior H = ∅) :
    IsNowhereDense ((Subtype.val : D → V) ⁻¹' H) := by
  apply (closedH.preimage continuous_subtype_val).isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : D → V) ⁻¹' H)))
  have hx : (w : V) ∈ U := show w ∈ (Subtype.val : D → V) ⁻¹' U from he.symm ▸ hw
  obtain ⟨v,hv⟩ := mem_closure_iff_nhds.mp (denseInterior w.2) U (hU.mem_nhds hx)
  have inc : U ∩ interior D ⊆ H := by
    intro z hz
    let u : D := ⟨z,interior_subset hz.2⟩
    have hu : u ∈ (Subtype.val : D → V) ⁻¹' U := hz.1
    have hu' : u ∈ interior ((Subtype.val : D → V) ⁻¹' H) := he ▸ hu
    exact (show u ∈ ((Subtype.val : D → V) ⁻¹' H) from interior_subset hu')
  have hv' := interior_maximal inc (hU.inter isOpen_interior) hv
  exact (show v ∈ (∅ : Set V) from emptyH ▸ hv').elim

private lemma rowPolytope_dense_interior (d : ℕ) :
    rowPolytope d ⊆ closure (interior (rowPolytope d)) := by
  have cv : Convex ℝ (rowPolytope d) := by
    intro u hu v hv a b ha hb hab x y
    have free (x y : ChartState d) : freeEntry (a • u + b • v) x y =
        a * freeEntry u x y + b * freeEntry v x y := by
      unfold freeEntry
      split_ifs <;> simp [smul_eq_mul]
    have eq : rowChart (a • u + b • v) x y = a * rowChart u x y + b * rowChart v x y := by
      simp only [rowChart, free, Finset.sum_add_distrib, ← Finset.mul_sum]
      split_ifs <;> linarith only [hab]
    rw [eq]
    exact add_nonneg (mul_nonneg ha (hu x y)) (mul_nonneg hb (hv x y))
  let c : ℝ := (Fintype.card (ChartState d) : ℝ)⁻¹
  have cp : 0 < c := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  obtain ⟨w,hw,_⟩ := (rowChart_stochastic_coordinates d).2 (fun _ _ => c)
    (by intro x; simp [c,Finset.sum_const,nsmul_eq_mul,show (d : ℝ) + 4 ≠ 0 by positivity])
  let U := {v : ChartCoordinates d | ∀ x y, 0 < rowChart v x y}
  have op : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun y =>
      isOpen_lt continuous_const (rowChart_continuous x y)
  have inside : U ⊆ rowPolytope d := fun _ h x y => (h x y).le
  have w' : w ∈ U := fun x y => hw x y ▸ cp
  rw [cv.closure_interior_eq_closure_of_nonempty_interior ⟨w,interior_maximal inside op w'⟩]
  exact subset_closure

def chartKernel {d : ℕ} (w : ChartCoordinates d) (x y : ChartState d) : ℝ≥0∞ :=
  ENNReal.ofReal (rowChart w x y)

def reversiblePolytopePoints (d : ℕ) : Set (ChartCoordinates d) :=
  {w | w ∈ rowPolytope d ∧ SourceCycleIrreducible (chartKernel w) ∧
    (∀ x y, 0 < chartKernel w x y ↔ 0 < chartKernel w y x) ∧
    ∃ μ : Measure (ChartState d), SourceReversibleMeasure (chartKernel w) μ}

private lemma chart_rows {d : ℕ} {w : ChartCoordinates d} (hw : w ∈ rowPolytope d)
    (x : ChartState d) : ∑' y, chartKernel w x y = 1 := by
  rw [tsum_fintype]
  simp only [chartKernel, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw x i),
    (rowChart_stochastic_coordinates d).1, ENNReal.ofReal_one]

def directedCyclePolynomial {E : Type*} {n : ℕ} (v : Fin (n+1) → E) : MvPolynomial (E × E) ℝ :=
  (∏ i : Fin n, MvPolynomial.X (v i.castSucc, v i.succ)) -
    ∏ i : Fin n, MvPolynomial.X (v i.succ, v i.castSucc)

theorem reversible_cycle_polynomial_vanishes {d : ℕ} {w : ChartCoordinates d}
    (hw : w ∈ reversiblePolytopePoints d) (n : ℕ) (v : Fin (n+1) → ChartState d)
    (closedWalk : v (Fin.last n) = v 0) :
    MvPolynomial.eval (fun p => rowChart w p.1 p.2) (directedCyclePolynomial v) = 0 := by
  have hc := ((kolmogorov_full_source_theorem _ (chart_rows hw.1) hw.2.1 hw.2.2.1).1.mp
    hw.2.2.2) n v closedWalk
  have eq := congrArg ENNReal.toReal hc
  have convert (x y) : (chartKernel w x y).toReal = rowChart w x y := ENNReal.toReal_ofReal (hw.1 x y)
  simpa [directedCyclePolynomial, map_prod, sub_eq_zero, ENNReal.toReal_prod, convert] using eq

theorem reversible_kernels_polytope_negligible (d : ℕ) :
    volume (reversiblePolytopePoints d) = 0 ∧
      IsNowhereDense ((Subtype.val : rowPolytope d → ChartCoordinates d) ⁻¹' reversiblePolytopePoints d) := by
  let z : ChartState d := ⟨2,by omega⟩
  have h01 : (0 : ChartState d) ≠ 1 := zero_ne_one
  have h02 : (0 : ChartState d) ≠ z := fun h => by
    have e := congrArg Fin.val h
    change 0 = 2 at e
    omega
  have h12 : (1 : ChartState d) ≠ z := fun h => by
    have e := congrArg Fin.val h
    change (1 : ChartState d).val = 2 at e
    simp at e
  let a : ChartRemainder d := ⟨(1,z),h12,by simp [h01.symm]⟩
  let b : ChartRemainder d := ⟨(z,0),h02.symm,by simp [h02.symm]⟩
  let c : ChartRemainder d := ⟨(1,0),h01.symm,by simp [h01.symm]⟩
  let e : ChartRemainder d := ⟨(z,1),h12.symm,by simp [h02.symm]⟩
  let f : ChartRemainder d := ⟨(0,z),h02,by simp [h12.symm]⟩
  let H := {w : ChartCoordinates d | w.2 * w.1 a * w.1 b = w.1 c * w.1 e * w.1 f}
  have zeroH : volume H = 0 := triangle_slice_null a b c e f
  have closedH : IsClosed H := isClosed_eq (by fun_prop) (by fun_prop)
  have contains : reversiblePolytopePoints d ⊆ H := by
    intro w hw
    have h := reversible_cycle_polynomial_vanishes hw 3 ![0,1,z,0] (by rfl)
    simpa [H,a,b,c,e,f,directedCyclePolynomial, Fin.prod_univ_succ, rowChart, freeEntry,
      h01,h02,h12,h01.symm,h02.symm,h12.symm,mul_assoc,sub_eq_zero] using h
  exact ⟨measure_mono_null contains zeroH,
    (relative_closed_null (rowPolytope_dense_interior d) closedH (volume.interior_eq_empty_of_null zeroH)).mono
      (preimage_mono contains)⟩

def stochasticMatrixPolytope (d : ℕ) : Set (Matrix (ChartState d) (ChartState d) ℝ) :=
  {K | (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1}

/-- The intrinsic coordinates give the usual relative topology on the matrix polytope. -/
theorem stochastic_polytope_chart_homeomorphism (d : ℕ) :
    ∃ h : rowPolytope d ≃ₜ stochasticMatrixPolytope d,
      ∀ w x y, (h w).1 x y = rowChart w.1 x y := by
  let decode (M : Matrix (ChartState d) (ChartState d) ℝ) : ChartCoordinates d :=
    (fun j => M j.1.1 j.1.2, M 0 1)
  have inverse (w : ChartCoordinates d) : decode (rowChart w) = w := by
    apply Prod.ext
    · funext j
      simp [decode,rowChart,freeEntry,j.2.1,j.2.2]
    · simp [decode,rowChart,freeEntry,show (0 : ChartState d) ≠ 1 from zero_ne_one]
  have decode_eq (M : stochasticMatrixPolytope d) : rowChart (decode M.1) = M.1 := by
    obtain ⟨w,hw,_⟩ := (rowChart_stochastic_coordinates d).2 M.1 M.2.2
    have eq : rowChart w = M.1 := funext fun x => funext (hw x)
    rw [←eq, inverse]
  let fromMat (M : stochasticMatrixPolytope d) : rowPolytope d :=
    ⟨decode M.1, fun x y => by rw [decode_eq]; exact M.2.1 x y⟩
  let toMat (w : rowPolytope d) : stochasticMatrixPolytope d :=
    ⟨rowChart w.1,w.2,(rowChart_stochastic_coordinates d).1 w.1⟩
  refine ⟨{ toFun := toMat, invFun := fromMat, left_inv := fun w => Subtype.ext (inverse w.1),
            right_inv := fun M => Subtype.ext (decode_eq M), continuous_toFun := ?_,
            continuous_invFun := ?_ }, fun _ _ _ => rfl⟩
  · apply Continuous.subtype_mk
    exact continuous_pi fun x => continuous_pi fun y => (rowChart_continuous x y).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    have entry (x y : ChartState d) : Continuous (fun M : stochasticMatrixPolytope d => M.1 x y) := by
      exact ((continuous_apply (A := fun _ : ChartState d => ℝ) y).comp
        (continuous_apply (A := fun _ : ChartState d => ChartState d → ℝ) x)).comp continuous_subtype_val
    exact (continuous_pi fun i : ChartRemainder d => entry i.1.1 i.1.2).prodMk (entry 0 1)

theorem reversible_kernel_cycle_equations {E : Type*} [Countable E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (irr : SourceCycleIrreducible K)
    (symm : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    (∃ μ : Measure E, SourceReversibleMeasure K μ) ↔
      ∀ (n : ℕ) (v : Fin (n+1) → E), v (Fin.last n) = v 0 →
        MvPolynomial.eval (fun p => (K p.1 p.2).toReal) (directedCyclePolynomial v) = 0 := by
  rw [(kolmogorov_full_source_theorem K rows irr symm).1]
  have finite {n : ℕ} (u v : Fin n → E) :
      (∏ i, K (u i) (v i)) ≠ ⊤ := ENNReal.prod_ne_top fun _ _ =>
    sourceCycleKernel_entry_finite K rows _ _
  constructor
  · intro h n v hv
    simpa [directedCyclePolynomial,sub_eq_zero,ENNReal.toReal_prod] using congrArg ENNReal.toReal (h n v hv)
  · intro h n v hv
    apply (ENNReal.toReal_eq_toReal_iff' (finite _ _) (finite _ _)).mp
    simpa [directedCyclePolynomial,sub_eq_zero,ENNReal.toReal_prod] using h n v hv

end ProSto.Markov
