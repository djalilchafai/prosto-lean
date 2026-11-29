import ProSto.Markov.SourcePositiveNullInvariantMeasures
import ProSto.Markov.NaturalPositivePaths
import Mathlib.Probability.Distributions.Geometric

/-! The reflected walk at zero for arbitrary bias, French lines 1991–1997. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov

def reflectedWalkKernel (p : ℝ≥0) (x y : ℕ) : ℝ≥0∞ :=
  (if y=x+1 then (p:ℝ≥0∞) else 0) +
  (if x=0 ∧ y=0 then ((1-p : ℝ≥0):ℝ≥0∞) else 0) +
  (if x=y+1 then ((1-p : ℝ≥0):ℝ≥0∞) else 0)

def reflectedWalkWeight (p : ℝ≥0) (x : ℕ) : ℝ≥0∞ := ((p/(1-p))^x : ℝ≥0)

def reflectedWalkMeasure (p : ℝ≥0) : Measure ℕ := Measure.sum fun x =>
  reflectedWalkWeight p x • Measure.dirac x

theorem reflected_walk_transition (p : ℝ≥0) (hp : 0<p) (h1 : p<1) :
    let K := reflectedWalkKernel p
    (∀ x, ∑' y,K x y=1) ∧
    (∀ x,K x (x+1)=p ∧ K (x+1) x=((1-p:ℝ≥0):ℝ≥0∞)) ∧
    K 0 0=((1-p:ℝ≥0):ℝ≥0∞) ∧ K 0 1=p ∧ (∀ x y,sourceKernelLeads K x y) := by
  intro K
  have mass : (p:ℝ≥0∞) + ((1-p:ℝ≥0):ℝ≥0∞)=1 := by
    exact_mod_cast add_tsub_cancel_of_le h1.le
  have ent (x : ℕ) : K x (x+1)=p ∧ K (x+1) x=((1-p:ℝ≥0):ℝ≥0∞) := by
    constructor <;> simp [K,reflectedWalkKernel] <;> omega
  refine ⟨?_,ent,by simp [K,reflectedWalkKernel],(ent 0).1,?_⟩
  · intro x; cases x <;> simpa [K,reflectedWalkKernel,ENNReal.tsum_add] using mass
  · exact naturalNearestNeighbor_irreducible K (fun x => (ent x).1 ▸ ENNReal.coe_pos.mpr hp)
      (fun x => (ent x).2 ▸ ENNReal.coe_pos.mpr (tsub_pos_of_lt h1))

theorem reflected_walk_weight_invariance (p : ℝ≥0) (hp : 0<p) (h1 : p<1) :
    let μ := reflectedWalkMeasure p
    let K := reflectedWalkKernel p
    (∀ x,μ {x}= ((p/(1-p))^x : ℝ≥0)) ∧ chapterInvariantMeasure K μ ∧
    μ univ = (∑' n : ℕ,(((p/(1-p))^n:ℝ≥0):ℝ≥0∞)) ∧
    (μ univ<⊤ ↔ p<1-p) ∧ (μ univ<⊤ ↔ (p:ℝ)<1/2) := by
  intro μ K
  let q : ℝ≥0 := 1-p
  let r := p/q
  have hq : 0<q := tsub_pos_of_lt h1
  have qr : q*r=p := by dsimp [r]; rw [mul_comm,div_mul_cancel₀ _ hq.ne']
  have total : q+p=1 := tsub_add_cancel_of_le h1.le
  have hpow (n : ℕ) : q*r^(n+1)=p*r^n := by rw [pow_succ']; rw [←mul_assoc,qr]
  have atoms (n : ℕ) : μ {n}= ((r^n:ℝ≥0):ℝ≥0∞) := Measure.sum_smul_dirac_singleton
  have balance : InvariantENNWeight K (fun n => μ {n}) := by
    intro y
    cases y with
    | zero =>
      simp only [K,reflectedWalkKernel,add_mul,ite_mul,zero_mul,ENNReal.tsum_add,atoms]
      simp
      change (q:ℝ≥0∞) + (q:ℝ≥0∞)*(r:ℝ≥0∞)=1
      exact_mod_cast qr ▸ total
    | succ n =>
      simp [K,reflectedWalkKernel,add_mul,ite_mul,ENNReal.tsum_add,atoms]
      change (p:ℝ≥0∞)*(r:ℝ≥0∞)^n + (q:ℝ≥0∞)*(r:ℝ≥0∞)^(n+2)=(r:ℝ≥0∞)^(n+1)
      exact_mod_cast (show p*r^n+q*r^(n+2)=r^(n+1) by
        rw [←hpow n,hpow (n+1),←add_mul,total,one_mul])
  have mass : μ univ=∑' n : ℕ,((r^n:ℝ≥0):ℝ≥0∞) := by
    simp [μ,reflectedWalkMeasure,reflectedWalkWeight,Measure.sum_apply,q,r]
  have mfin : μ univ<⊤ ↔ p<q := by
    rw [mass]
    simp only [ENNReal.coe_pow,tsum_geometric_lt_top,ENNReal.coe_lt_one_iff]
    exact div_lt_one hq
  have pr : (p:ℝ)<1/2 ↔ p<q := by
    have he : (q:ℝ)=1-(p:ℝ) := NNReal.coe_sub h1.le
    change (p:ℝ)<1/2 ↔ (p:ℝ)<(q:ℝ)
    rw [he]; constructor <;> intro h <;> linarith
  refine ⟨atoms,⟨?_,fun n => (atoms n).trans_ne ENNReal.coe_ne_top,balance⟩,mass,mfin,mfin.trans pr.symm⟩
  intro h
  have hh := atoms 0
  simp [h] at hh

theorem reflected_walk_inward_geometric_law (p : ℝ≥0) (hp : 0<p) (h1 : p<1) (hin : (p:ℝ)<1/2) :
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p hp h1).1
    let r := (p/(1-p) : ℝ≥0)
    let θ : unitInterval := ⟨1-(r:ℝ),by
      have hq : 0<(1-p:ℝ≥0) := tsub_pos_of_lt h1
      have hpr : p<1-p := by change (p:ℝ)<((1-p:ℝ≥0):ℝ); rw [NNReal.coe_sub h1.le,NNReal.coe_one]; linarith
      have hlt : r<1 := (div_lt_one hq).mpr hpr
      constructor <;> linarith [show (r:ℝ)<1 from hlt,r.property]⟩
    let π := geometricMeasure θ
    chapterInvariantMeasure K π ∧ (∀ x,chapterPositiveRecurrent K hr x) ∧
    (∀ ν : Measure ℕ,IsProbabilityMeasure ν → chapterInvariantMeasure K ν → ν=π) := by
  intro K hr r θ π
  have hw := reflected_walk_weight_invariance p hp h1
  have hq : 0<(1-p:ℝ≥0) := tsub_pos_of_lt h1
  have hpr : p<1-p := by change (p:ℝ)<((1-p:ℝ≥0):ℝ); rw [NNReal.coe_sub h1.le,NNReal.coe_one]; linarith
  have hrlt : (r:ℝ)<1 := (div_lt_one hq).mpr hpr
  have θpos : 0<(θ:ℝ) := sub_pos.mpr hrlt
  have θnz : θ≠0 := fun he => θpos.ne' (congrArg Subtype.val he)
  have atom (n : ℕ) : π {n} = ENNReal.ofReal (θ:ℝ) * (reflectedWalkMeasure p) {n} := by
    rw [show π=geometricMeasure θ from rfl,geometricMeasure_singleton θnz,hw.1]
    have er : 1-(θ:ℝ)=(r:ℝ) := by dsimp [θ]; ring
    rw [er,ENNReal.ofReal_mul (pow_nonneg (show 0≤(r:ℝ) from r.property) n),ENNReal.ofReal_pow (show 0≤(r:ℝ) from r.property),
      ENNReal.ofReal_coe_nnreal,mul_comm]
    rfl
  have hπ : chapterInvariantMeasure K π := by
    refine ⟨NeZero.ne _,fun n => measure_ne_top _ _,fun y => ?_⟩
    simp only [atom,←mul_left_comm (ENNReal.ofReal (θ:ℝ)),ENNReal.tsum_mul_left]
    exact congrArg (fun z => ENNReal.ofReal (θ:ℝ)*z) (hw.2.1.2.2 y)
  have hpos := original_invariant_law_implies_positive_recurrence K hr
    (reflected_walk_transition p hp h1).2.2.2.2 π hπ
  have hrec (x : ℕ) := (sourceStateRecurrent_iff_actual_return K hr x).mp (hpos x).1
  have dc := (positive_null_invariant_measure_dichotomy K hr (reflected_walk_transition p hp h1).2.2.2.2 hrec 0).2
  refine ⟨hπ,hpos,fun ν hν hm => ?_⟩
  rcases dc with h|h
  · exact h.2.2.1.unique ⟨hν,hm⟩ ⟨inferInstance,hπ⟩
  · exact ((hpos 0).2.ne (h.1 0).2).elim
end ProSto.Markov
