import ProSto.Poisson.PoissonStereographicGeometry

/-! Actual circle arcs of the inverse stereographic images, with the
inverse coordinate identity ensuring that no parametrization proxy or
multiple winding is substituted for the images themselves. -/
open Set
noncomputable section
namespace ProSto.Poisson

theorem poissonStereographicPoint_inverse (t : ℝ) :
    (poissonStereographicPoint t : ℂ).im / (1+(poissonStereographicPoint t : ℂ).re) = t := by
  rw [poissonStereographicPoint_re,poissonStereographicPoint_im]
  have hd : (1+t^2 : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem poissonStereographicPoint_injective : Function.Injective poissonStereographicPoint := by
  intro s t h
  have hh := congrArg (fun z : Circle => (z : ℂ).im / (1+(z : ℂ).re)) h
  simpa only [poissonStereographicPoint_inverse] using hh

def poissonStereographicCircleArc (s t : ℝ) : Set Circle :=
  {z | ∃ u : ℝ, s < u ∧ u ≤ t ∧ poissonStereographicPoint u = z}

theorem poissonStereographicPoint_mem_arc (s t u : ℝ) :
    poissonStereographicPoint u ∈ poissonStereographicCircleArc s t ↔ s < u ∧ u ≤ t := by
  constructor
  · rintro ⟨v,hsv,hvt,hv⟩
    have he := poissonStereographicPoint_injective hv
    simpa only [he] using And.intro hsv hvt
  · rintro ⟨hs,ht⟩
    exact ⟨u,hs,ht,rfl⟩

end ProSto.Poisson
