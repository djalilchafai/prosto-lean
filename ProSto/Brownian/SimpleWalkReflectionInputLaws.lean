import ProSto.Brownian.SimpleWalkReflectionFiniteLaw

/-! D17 primitive integer ±1 increments give actual independent fair bits and
uniform finite words on the original probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian.SimpleWalkReflection

def incrementLaw : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1+(2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)
instance incrementLaw_probability : IsProbabilityMeasure incrementLaw := by
  constructor
  simpa [incrementLaw] using ENNReal.inv_two_add_inv_two

def fairBoolLaw : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
instance fairBoolLaw_probability : IsProbabilityMeasure fairBoolLaw := by
  constructor
  rw [fairBoolLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp) (by simp)

def encode (z : ℤ) : Bool := if z=1 then true else false

theorem encode_measurable : Measurable encode :=
  measurable_const.ite (measurableSet_singleton (1 : ℤ)) measurable_const

theorem incrementLaw_support : ∀ᵐ z ∂incrementLaw, z = -1 ∨ z=1 := by simp [incrementLaw]

theorem sign_encode (z : ℤ) (hz : z = -1 ∨ z=1) : sign (encode z)=z := by
  rcases hz with rfl | rfl <;> norm_num [encode,sign]

theorem encode_map_law : incrementLaw.map encode=fairBoolLaw := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply encode_measurable (measurableSet_singleton b)]
  cases b <;>
    norm_num [incrementLaw,fairBoolLaw,add_apply,smul_apply,encode]

theorem encode_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → ℤ) (h : HasLaw Z incrementLaw P) :
    HasLaw (fun ω => encode (Z ω)) fairBoolLaw P := by
  have he : HasLaw encode fairBoolLaw incrementLaw := ⟨encode_measurable.aemeasurable,encode_map_law⟩
  exact he.fun_comp h

theorem fairBool_pi_eq_wordLaw (n : ℕ) :
    Measure.pi (fun _ : Fin n => fairBoolLaw)=wordLaw n := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.pi_singleton]
  simp [fairBoolLaw,wordLaw]
  exact ENNReal.inv_pow.symm

def encodedWord {Ω : Type*} (Z : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : Word n :=
  fun i => encode (Z i.val ω)

theorem encodedWord_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℤ)
    (hind : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) incrementLaw P) (n : ℕ) :
    HasLaw (encodedWord Z n) (wordLaw n) P := by
  have hfin : iIndepFun (fun i : Fin n => Z i.val) P := hind.precomp Fin.val_injective
  have hbits : iIndepFun (fun i : Fin n => fun ω => encode (Z i.val ω)) P :=
    hfin.comp (fun _ => encode) (fun _ => encode_measurable)
  have hh := hbits.hasLaw_pi (fun i : Fin n => encode_hasLaw (Z i.val) (hlaw i.val))
  rw [fairBool_pi_eq_wordLaw] at hh
  exact hh
end ProSto.Brownian.SimpleWalkReflection
