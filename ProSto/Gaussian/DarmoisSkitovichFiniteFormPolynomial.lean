import ProSto.Gaussian.DarmoisSkitovichDirectionalIsolation
import ProSto.Gaussian.DarmoisSkitovichLocalPolynomialCharacterization

/-! A finite family of distinct linear directions gives a local polynomial
for any selected summand. The target coordinate is reindexed explicitly;
no nonempty-dimension convention is hidden. This is a functional equation
prerequisite, not the final probability characterization. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_finite_form_local_polynomial {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ → ℝ) (F G : ℝ → ℝ) (i : ι)
    (ha : a i ≠ 0) (hb : b i ≠ 0)
    (hd : ∀ j, j ≠ i → a i*b j-b i*a j ≠ 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (f i) t)
    (he : (fun z : ℝ × ℝ => ∑ j, f j (darmoisSkitovichArgument (a j) (b j) z))
      =ᶠ[𝓝 (0,0)] (fun z => F z.1+G z.2)) :
    ∃ d : ℕ, ∃ r > 0, ∃ c : Fin (d+1) → ℝ, ∀ t : ℝ, |t| < r →
      f i t = ∑ k, c k*t^(k:ℕ) := by
  classical
  have hcard : Fintype.card ι ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  let e₀ : Fin (n+1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let e : Fin (n+1) ≃ ι := e₀.trans (Equiv.swap (e₀ 0) i)
  have he0 : e 0 = i := by simp [e]
  have hdet (j : Fin n) : a (e 0)*b (e j.succ)-b (e 0)*a (e j.succ) ≠ 0 := by
    have hne : e j.succ ≠ i := by
      intro hij
      have hidx : j.succ = (0 : Fin (n+1)) := e.injective (hij.trans he0.symm)
      exact Fin.succ_ne_zero j hidx
    simpa only [he0] using hd (e j.succ) hne
  have he' : (fun z : ℝ × ℝ => ∑ j : Fin (n+1),
      f (e j) (darmoisSkitovichArgument (a (e j)) (b (e j)) z))
      =ᶠ[𝓝 (0,0)] (fun z => F z.1+G z.2) := by
    filter_upwards [he] with z hz
    exact (e.sum_comp (fun j => f j (darmoisSkitovichArgument (a j) (b j) z))).trans hz
  have hD := darmoisSkitovich_directional_isolation (fun j => a (e j)) (fun j => b (e j))
    (by simpa only [he0] using ha) (by simpa only [he0] using hb) hdet
    (fun j => f (e j)) F G he'
  have hDi : ∀ᶠ z : ℝ × (Fin (n+2) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) (f i) z.1 = 0 := by
    simpa only [he0] using hD
  obtain ⟨r,hr,c,hc⟩ := darmoisSkitovich_local_polynomial_characterization (n+1) (f i) hf hDi
  exact ⟨n+1,r,hr,c,hc⟩

end ProSto.Gaussian
