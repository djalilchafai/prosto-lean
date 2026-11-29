import ProSto.Gaussian.VgcovSourceIndependence

/-! Independence of Euclidean coordinate subvectors and their cross-covariance
matrices in `ch-gaussiennes.tex`, lines 175–179. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The Gaussian subvectors supported on a finite family of coordinate sets are
mutually independent if and only if the cross-covariance blocks satisfy
`Kᵢⱼ = Kⱼᵢᵀ = 0` for every distinct pair of blocks. -/
theorem gaussian_subvectors_independent_iff_cross_blocks_zero
    {Ω ι r : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {P : Measure Ω} (X : Ω → EuclideanSpace ℝ ι)
    (m : EuclideanSpace ℝ ι) (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m K) P) (I : r → Finset ι) :
    let block := fun i j : r => K.submatrix (Subtype.val : I i → ι) (Subtype.val : I j → ι)
    iIndepFun (fun i ω => WithLp.toLp 2 (fun k : I i => X ω k.val)) P ↔
      ∀ i j, i ≠ j → block i j = (block j i).transpose ∧ (block j i).transpose = 0 := by
  let coordinates := fun (i : r) (ω : Ω) (k : I i) => X ω k.val
  have hEntries := vgcov_source_block_equivalence X m K hK hX (fun i (k : I i) => k.val)
  constructor
  · intro h i j hij
    have hPi : iIndepFun coordinates P := h.comp (fun i => (WithLp.ofLp : EuclideanSpace ℝ (I i) → _))
      (fun i => (MeasurableEquiv.toLp 2 ((I i) → ℝ)).symm.measurable)
    have hZero := hEntries.mp hPi
    constructor
    · ext a b
      exact (hZero i j hij a b).trans (hZero j i hij.symm b a).symm
    · ext a b
      exact hZero j i hij.symm b a
  · intro h
    have hPi : iIndepFun coordinates P := hEntries.mpr (by
      intro i j hij a b
      obtain ⟨hSym, hZero⟩ := h i j hij
      exact congrFun (congrFun (hSym.trans hZero) a) b)
    exact hPi.comp (fun i => (WithLp.toLp 2 : ((I i) → ℝ) → EuclideanSpace ℝ (I i)))
      (fun i => (MeasurableEquiv.toLp 2 ((I i) → ℝ)).measurable)

end ProSto.Gaussian
