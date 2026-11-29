import ProSto.Brownian.SimpleWalkReflectionWords

/-! D17: actual first-hit reflection is an involution on finite words. -/
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ProSto.Brownian.SimpleWalkReflection

def Hit {n : ℕ} (w : Word n) (a : ℤ) : Prop := ∃ k ≤ n, position w k=a

def firstHit {n : ℕ} (w : Word n) (a : ℤ) : ℕ :=
  if h : Hit w a then Nat.find h else n+1

def reflect {n : ℕ} (w : Word n) (a : ℤ) : Word n := reflectAt w (firstHit w a)

theorem firstHit_spec {n : ℕ} (w : Word n) (a : ℤ) (h : Hit w a) :
    firstHit w a ≤ n ∧ position w (firstHit w a)=a := by
  simpa only [firstHit,dite_eq_left h] using Nat.find_spec h

theorem no_hit_before_first {n : ℕ} (w : Word n) (a : ℤ) (h : Hit w a)
    (k : ℕ) (hk : k < firstHit w a) (hkn : k ≤ n) : position w k≠a := by
  intro he
  have hk' : k < Nat.find h := by simpa only [firstHit,dite_eq_left h] using hk
  exact Nat.find_min h hk' ⟨hkn,he⟩

theorem reflect_of_no_hit {n : ℕ} (w : Word n) (a : ℤ) (h : ¬Hit w a) : reflect w a=w := by
  unfold reflect
  rw [firstHit,dite_eq_right h]
  exact reflectAt_after_word w (n+1) (Nat.le_succ n)

theorem hit_reflect {n : ℕ} (w : Word n) (a : ℤ) (h : Hit w a) : Hit (reflect w a) a := by
  refine ⟨firstHit w a,(firstHit_spec w a h).1,?_⟩
  rw [reflect,position_reflectAt_before w _ _ le_rfl]
  exact (firstHit_spec w a h).2

theorem firstHit_reflect {n : ℕ} (w : Word n) (a : ℤ) (h : Hit w a) :
    firstHit (reflect w a) a=firstHit w a := by
  have hr := hit_reflect w a h
  apply le_antisymm
  · have hk := (firstHit_spec w a h).1
    have hp : position (reflect w a) (firstHit w a)=a := by
      rw [reflect,position_reflectAt_before w _ _ le_rfl]
      exact (firstHit_spec w a h).2
    simpa only [firstHit,dite_eq_left hr] using Nat.find_min' hr ⟨hk,hp⟩
  · by_contra hh
    have hlt : firstHit (reflect w a) a < firstHit w a := lt_of_not_ge hh
    have hbad := no_hit_before_first w a h _ hlt (firstHit_spec (reflect w a) a hr).1
    have he := (firstHit_spec (reflect w a) a hr).2
    have hp := position_reflectAt_before w (firstHit w a) (firstHit (reflect w a) a) hlt.le
    have he' : position (reflectAt w (firstHit w a)) (firstHit (reflect w a) a)=a := he
    exact hbad (hp.symm.trans he')

theorem reflect_involutive {n : ℕ} (w : Word n) (a : ℤ) : reflect (reflect w a) a=w := by
  by_cases h : Hit w a
  · change reflectAt (reflectAt w (firstHit w a)) (firstHit (reflect w a) a)=w
    rw [firstHit_reflect w a h]
    exact reflectAt_involutive w _
  · simp only [reflect_of_no_hit w a h]

theorem reflect_terminal {n : ℕ} (w : Word n) (a : ℤ) (h : Hit w a) :
    position (reflect w a) n=2*a-position w n := by
  rw [reflect,position_reflectAt_after w _ _ (firstHit_spec w a h).1,
    (firstHit_spec w a h).2]

def Below {n : ℕ} (w : Word n) (a : ℤ) : Prop := Hit w a ∧ position w n<a

def Above {n : ℕ} (w : Word n) (a : ℤ) : Prop := a<position w n

theorem above_reflect_of_below {n : ℕ} (w : Word n) (a : ℤ) (h : Below w a) :
    Above (reflect w a) a := by
  unfold Above
  rw [reflect_terminal w a h.1]
  have hh := h.2
  omega

theorem below_reflect_of_above {n : ℕ} (w : Word n) (a : ℤ) (ha : 0 ≤ a) (h : Above w a) :
    Below (reflect w a) a := by
  have hh : Hit w a := hit_of_terminal_ge w a ha n le_rfl h.le
  refine ⟨hit_reflect w a hh,?_⟩
  rw [reflect_terminal w a hh]
  change a<position w n at h
  omega

/-- The actual reflection pairs the hit-and-below words with words strictly
above the level. Its inverse is the same first-hit reflection. -/
def belowEquivAbove {n : ℕ} (a : ℤ) (ha : 0 ≤ a) :
    {w : Word n // Below w a} ≃ {w : Word n // Above w a} where
  toFun w := ⟨reflect w.val a,above_reflect_of_below w.val a w.property⟩
  invFun w := ⟨reflect w.val a,below_reflect_of_above w.val a ha w.property⟩
  left_inv w := Subtype.ext (reflect_involutive w.val a)
  right_inv w := Subtype.ext (reflect_involutive w.val a)
end ProSto.Brownian.SimpleWalkReflection
