import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A strictly superharmonic potential for the six-neighbor cubic walk. -/
open Finset
noncomputable section
namespace ProSto.Markov

private def comparisonPolynomial (u : ℝ) := 1-u/4+u^2/6

private theorem quartic_bound (u : ℝ) (hu : |u| ≤ 1/100) :
    1 ≤ (1+u) * (comparisonPolynomial u)^4 := by
  have bnd (n : ℕ) : |u^(n+1)| ≤ 1/100 := by
    rw [pow_succ,abs_mul,abs_pow]
    have hp : |u|^n ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (by simpa using hu)
  have lim (n : ℕ) := abs_le.mp (bnd n)
  have r : 0 ≤ 16*u^7-80*u^6+504*u^5-1344*u^4+4185*u^3-5535*u^2+9936*u+864 := by
    norm_num at *
    linarith [(lim 0).1,(lim 1).2,(lim 2).1,(lim 3).2,(lim 4).1,(lim 5).2,(lim 6).1]
  have prod := mul_nonneg (sq_nonneg u) r
  unfold comparisonPolynomial
  nlinarith only [prod]

def cubicRadialProfile (s : ℝ) := (Real.sqrt (Real.sqrt s))⁻¹
private theorem profile_pow (s : ℝ) (h : 0<s) : cubicRadialProfile s ^ 4 = s⁻¹ := by
  rw [cubicRadialProfile,inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h.le]

private theorem profile_step (s d : ℝ) (hs : 0<s) (hu : |d/s| ≤ 1/100) :
    cubicRadialProfile (s+d) ≤ cubicRadialProfile s * comparisonPolynomial (d/s) := by
  let u := d/s
  have h := abs_le.mp hu
  have ds : d=u*s := by dsimp [u]; field_simp
  have hn : 0 < 1+u := by dsimp [u]; linarith [h.1]
  have hd : s+d = s*(1+u) := by rw [ds]; ring
  have hp : 0 < comparisonPolynomial u := by
    unfold comparisonPolynomial
    have ub : u≤1/100 := h.2
    nlinarith [sq_nonneg u]
  apply le_of_not_gt
  intro he
  have rhs : 0 ≤ cubicRadialProfile s * comparisonPolynomial u := mul_nonneg (by unfold cubicRadialProfile; positivity) hp.le
  have p := pow_lt_pow_left₀ he rhs (show 4 ≠ 0 by decide)
  rw [mul_pow,profile_pow s hs,profile_pow (s+d) (hd ▸ mul_pos hs hn),hd,mul_inv_rev] at p
  have p' : comparisonPolynomial u ^ 4 < (1+u)⁻¹ := by
    rw [mul_comm (1+u)⁻¹ s⁻¹] at p
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp p
  rw [← one_div] at p'
  have bad := (lt_div_iff₀ hn).mp p'
  linarith [quartic_bound u hu,show comparisonPolynomial u ^4*(1+u)=(1+u)*comparisonPolynomial u ^4 from mul_comm _ _]

def cubicRadius (v : Fin 3 → ℝ) := 20000 + ∑ i, v i^2

def cubicPotential (v : Fin 3 → ℝ) := cubicRadialProfile (cubicRadius v)

theorem cubic_potential_pos (v : Fin 3 → ℝ) : 0 < cubicPotential v := by
  unfold cubicPotential cubicRadius cubicRadialProfile
  positivity

theorem cubic_potential_neighbors_strict (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, (cubicRadialProfile (cubicRadius a + (1+2*a i)) +
      cubicRadialProfile (cubicRadius a + (1-2*a i)))) < 6*cubicPotential a := by
  let s := cubicRadius a
  have hs : 0<s := by dsimp [s,cubicRadius]; positivity
  have sq (i : Fin 3) : a i^2 ≤ ∑ j, a j^2 :=
    Finset.single_le_sum (f:=fun j : Fin 3 => a j^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hu (i : Fin 3) : |(1+2*a i)/s| ≤ 1/100 ∧ |(1-2*a i)/s| ≤ 1/100 := by
    simp only [abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le]
    dsimp [s,cubicRadius]
    constructor <;> constructor <;> nlinarith [sq i,sq_nonneg (a i-100),sq_nonneg (a i+100)]
  have hb (i : Fin 3) := add_le_add (profile_step s (1+2*a i) hs (hu i).1)
    (profile_step s (1-2*a i) hs (hu i).2)
  apply (sum_le_sum (s:=univ) (fun i _ => hb i)).trans_lt
  change (∑ i : Fin 3, (cubicRadialProfile s * comparisonPolynomial ((1+2*a i)/s) +
    cubicRadialProfile s * comparisonPolynomial ((1-2*a i)/s))) < 6*cubicRadialProfile s
  simp_rw [←mul_add,←Finset.mul_sum]
  rw [mul_comm 6 (cubicRadialProfile s)]
  apply (mul_lt_mul_iff_right₀ (cubic_potential_pos a)).mpr
  simp only [comparisonPolynomial,Fin.sum_univ_three]
  field_simp [hs.ne']
  dsimp [s,cubicRadius]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]

end ProSto.Markov
