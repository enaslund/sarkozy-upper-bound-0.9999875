module

public import Supplement.SelectedMiddleL20TiltActiveFrame
public import Sarkozy.PositiveRoots.PairMatrix
public import Sarkozy.PositiveRoots.FiniteMatrixRestriction
public import Sarkozy.SpectralD.StarMatrixOrder

/-! The signed cubic order transferred to the eighteen active physical
core/private Fourier features. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV

abbrev Both := Group true ⊕ Group false

def index : Both → Idx := Sum.elim toIdx toIdx

def embedding : Both ↪ Idx := ⟨index,by decide +kernel⟩

noncomputable def realMatrix (lam : ℝ) (i j : Both) := (Mlam lam (index i) (index j)).re
noncomputable def imagMatrix (lam : ℝ) (i j : Both) := (Mlam lam (index i) (index j)).im

theorem matrix (lam : ℝ) : StarMatrix.matI (realMatrix lam) (imagMatrix lam)=
    fun i j=>Mlam lam (embedding i) (embedding j) := by
  funext i j
  apply Complex.ext <;> simp [StarMatrix.matI,realMatrix,imagMatrix,embedding,Complex.mul_re,Complex.mul_im]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def joint (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) : Both→ZMod p→ℂ :=
  Sum.elim (coefficients hne u v true) (coefficients hne u v false)

noncomputable def moduleForm (hne : (injLabellings (ZMod p) G6).Nonempty) (lam : ℝ)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  rp p*(StarMatrix.blockForm (realMatrix lam) (imagMatrix lam) (joint hne u v) (joint hne u v)).re

theorem physical_cubic (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) {lam g : ℝ} (hlam : 0≤lam) (hlam2 : lam^2≤234)
    (hg : 0<g) (hcubic : 0≤3*g^3+lam*g^2-90*g-26*lam)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    -(g*rp p)*((1+98*rp p)*nrm coreLaw u^2+(1+14*rp p)*nrm pairLaw v^2) ≤ moduleForm hne lam u v := by
  let J := joint hne u v
  have lead (x : Both→ℂ) : -g*(∑ i,‖x i‖^2)≤(qform (StarMatrix.matI (realMatrix lam) (imagMatrix lam)) x).re := by
    rw [matrix]
    exact lower_bound_submatrix (Mlam lam) embedding (Mlam_lower hlam hlam2 hg hcubic) x
  have mean (i : Both) : meanC (J i)=0 := by
    cases i <;> apply StarMatrix.meanC_featAdj
  have b := StarMatrix.blockForm_lower (by omega : p≠2) h3 _ _ lead J mean
  have a := physical_analysis hp h3 w hne u v
  have e : (∑ i,l2sq (J i))=(∑ i,l2sq (coefficients hne u v true i))+
      (∑ i,l2sq (coefficients hne u v false i)) := by rw [Fintype.sum_sum_type];rfl
  rw [←e] at a
  have c := mul_le_mul_of_nonpos_left a (neg_nonpos.mpr hg.le)
  apply (mul_le_mul_of_nonneg_left (c.trans b) (rp_nonneg (p:=p))).trans' ?_
  apply le_of_eq;ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
