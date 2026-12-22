module

public import Supplement.SelectedUpperRowLayerJointPhase
public import Sarkozy.JointRows.Eig

/-! The exact finite phase controls the actual Paley convolution, uniformly
at every prime congruent to 3 modulo 4, before any arm estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.FiveType Sarkozy.JointRows Sarkozy.SpectralC Sarkozy.SpectralD
open scoped BigOperators ComplexConjugate ComplexOrder

noncomputable def potential : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j=>(val T i j:ℝ)/1000000000
noncomputable def skewMatrix : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j=>(val Z i j:ℝ)
noncomputable def hermitian : Matrix (Fin 12) (Fin 12) ℂ := RowsA.cplx potential-Complex.I • RowsA.cplx skewMatrix

theorem phase_re (i j : Fin 12) : (hermitian i j).re=(val T i j:ℝ)/1000000000 := by
  simp [hermitian,RowsA.cplx,potential,skewMatrix]
theorem phase_im (i j : Fin 12) : (hermitian i j).im= -(val Z i j:ℝ) := by
  simp [hermitian,RowsA.cplx,potential,skewMatrix]

theorem phase_psd : hermitian.PosSemidef := by
  have zsk (i j : Fin 12) : val Z i j= -val Z j i := (by decide +kernel : ∀i j,val Z i j= -val Z j i) i j
  have herm : hermitian.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    apply Complex.ext
    · simpa only [RCLike.star_def,Complex.conj_re,phase_re] using congrArg (fun a : ℤ=>(a:ℝ)/1000000000) (symm _ _)
    · simp only [RCLike.star_def,Complex.conj_im,phase_im,neg_neg]
      exact_mod_cast zsk j i
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨herm,?_⟩
  intro x
  let h := star x ⬝ᵥ (hermitian *ᵥ x)
  have e (i j : Fin 12) : gaussian (val T i j) (imag i j)=(1000000000:ℂ)*hermitian i j := by
    apply Complex.ext <;> simp [gaussian,imag,Complex.mul_re,Complex.mul_im,phase_re,phase_im]
    ring
  have value : qform (fun i j=>gaussian (val T i j) (imag i j)) x=(1000000000:ℂ)*h := by
    simp only [qform,e,h,dotProduct,mulVec,mul_sum,Pi.star_apply,RCLike.star_def]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  have re := phase x
  rw [value,Complex.mul_re] at re
  norm_num at re
  have c := congrArg Complex.im (herm.star_dotProduct_mulVec_comm x x)
  change (star h).im=h.im at c
  simp only [RCLike.star_def,Complex.conj_im] at c
  exact Complex.nonneg_iff.mpr ⟨by change 0≤h.re;linarith only [re],by change 0=h.im;linarith only [c]⟩

theorem paley_phase {p : ℕ} [Fact p.Prime] (h3 : p%4=3) (y : ZMod p→Fin 12→ℝ) :
    -(FiniteLaw.uniform (ZMod p)).expect (fun t=>y t ⬝ᵥ (potential *ᵥ y t)) ≤
      Eig.zqForm (FiniteLaw.uniform (ZMod p)) (PaleyGauss.paley p) skewMatrix y :=
  Eig.heig_holds _ (PaleyGauss.paley_paleyLike h3) potential skewMatrix phase_psd y

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
