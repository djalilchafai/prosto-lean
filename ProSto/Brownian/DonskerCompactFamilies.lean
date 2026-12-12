import ProSto.Brownian.DonskerPathEquicontinuity

/-! Genuine compact sets in `C(ℝ₊,ℝ)` from prescribed local bounds and
moduli. Pointwise compactness is proved by Tychonoff; the moduli ensure
that every pointwise candidate is continuous, and Arzelà--Ascoli transfers
compactness to the actual compact-open topology. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

def donskerPathConstraints (M : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ R : ℕ, (∀ t : ℝ≥0, t ≤ (R : ℝ≥0)+1 → |f t| ≤ M R) ∧
    (∀ j : ℕ, ∀ s t : ℝ≥0, s ≤ (R : ℝ≥0)+1 → t ≤ (R : ℝ≥0)+1 →
      dist s t ≤ δ R j → |f s-f t| ≤ 1/((j : ℝ)+1))

def donskerCompactFamily (M : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) : Set C(ℝ≥0, ℝ) :=
  {w | donskerPathConstraints M δ w}

theorem donskerPathConstraints_closed (M : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) :
    IsClosed {f : ℝ≥0 → ℝ | donskerPathConstraints M δ f} := by
  simp only [donskerPathConstraints, ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro R
  apply IsClosed.inter
  · apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro ht
    exact isClosed_le (continuous_apply t).abs continuous_const
  · apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro hs
    apply isClosed_iInter
    intro ht
    apply isClosed_iInter
    intro hd
    exact isClosed_le ((continuous_apply s).sub (continuous_apply t)).abs continuous_const

theorem donskerPathConstraints_continuous (M : ℕ → ℝ) (δ : ℕ → ℕ → ℝ)
    (hδ : ∀ R j, 0 < δ R j) (f : ℝ≥0 → ℝ) (hf : donskerPathConstraints M δ f) :
    Continuous f := by
  have hh := donsker_modulus_equicontinuous (fun _ : Unit => f) δ hδ
    (fun _ R j s t hs ht hd => (hf R).2 j s t hs ht hd)
  exact hh.continuous ()

theorem donskerCompactFamily_isCompact (M : ℕ → ℝ) (δ : ℕ → ℕ → ℝ)
    (hδ : ∀ R j, 0 < δ R j) : IsCompact (donskerCompactFamily M δ) := by
  let F := {f : ℝ≥0 → ℝ | donskerPathConstraints M δ f}
  let K := {f : ℝ≥0 → ℝ | ∀ t : ℝ≥0, f t ∈ Icc (-(M ⌈(t : ℝ)⌉₊)) (M ⌈(t : ℝ)⌉₊)}
  have hK : IsCompact K := isCompact_pi_infinite (fun t => isCompact_Icc)
  have hsub : F ⊆ K := by
    intro f hf t
    have hceil : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have ht : t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0)+1 := by
      have hh : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ)+1 := by linarith
      exact_mod_cast hh
    exact abs_le.mp ((hf ⌈(t : ℝ)⌉₊).1 t ht)
  have hF : IsCompact F := hK.of_isClosed_subset (donskerPathConstraints_closed M δ) hsub
  have he : ContinuousMap.toFun '' donskerCompactFamily M δ = F := by
    ext f
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hf
      exact ⟨⟨f,donskerPathConstraints_continuous M δ hδ f hf⟩,hf,rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [he]
    exact hF
  · exact donsker_modulus_equicontinuous (fun w : donskerCompactFamily M δ => (w.val : ℝ≥0 → ℝ)) δ hδ
      (fun w R j s t hs ht hd => (w.property R).2 j s t hs ht hd)

end ProSto.Brownian
