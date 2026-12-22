module

public import Supplement.SelectedUpperRootHistoricalDegreeGram

/-! Reality of the physical conditional fields identifies the two square-class
matrices by complex conjugation, leaving one Hermitian-form test per prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings Sarkozy.Characters
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W] [DecidableEq W]
variable (D : Cuts.SpecData W) (hn : (injLabellings (ZMod p) D.G).Nonempty)

omit [Fact p.Prime] in
private theorem conj_psi {ι Y : Type*} (P : ι → Y → ZMod p → ℝ) (k : ι) (y : Y) (a : ZMod p) :
    conj (psiField P k y a)=psiField P k y a := by simp [psiField]

theorem conjugate (hp2 : p≠2) (ξ : ZMod p) (k l : D.cut.Half) :
    conj (matrix D hn ξ k l)=matrix D hn (-ξ) k l := by
  simp only [matrix,couplingM,gramΓ,gramP,ip,gaussOp,map_add,map_div₀,map_mul,map_sub,map_sum,
    map_one,map_inv₀,Complex.conj_natCast,Complex.conj_ofReal,conj_gaussEig hp2,conj_chiC,
    conj_psi]
  rfl

def OneTest (B : ℝ) : Prop := ∀ w : D.cut.Half → ℂ,
  (qform (matrix D hn 1) w).re ≤ (rp p)^2*B*Spectral.sqn w

theorem oneTest_iff (hp2 : p≠2) {B : ℝ} : OneTest D hn B ↔ Tests D hn B := by
  constructor
  · intro test σ hσ w
    rcases hσ with rfl|rfl
    · exact test w
    · have h := test (fun k => conj (w k))
      have hm : qform (matrix D hn (-1)) w = conj (qform (matrix D hn 1) (fun k => conj (w k))) := by
        simp only [qform,map_sum,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply,conjugate D hn hp2]
      rw [hm,Complex.conj_re]
      simpa only [Spectral.sqn,Complex.norm_conj] using h
  · exact fun h w => h 1 (Or.inl rfl) w

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeGram
