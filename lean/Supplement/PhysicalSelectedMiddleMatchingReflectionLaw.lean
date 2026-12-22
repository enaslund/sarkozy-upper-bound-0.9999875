module

public import Supplement.PhysicalSelectedMiddleMatchingReflectionPrice
public import Supplement.PhysicalSelectedMiddleMatchingPairTarget

/-! The ordinary matching-pair background needs only the single R₅ symmetry.
The project’s κ_H is obtained for the paired word without a G₆ assumption. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.EnvelopeSteps Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.ClassData MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def reflectionLaw (w : Target.Weil) (b c : Blk) (s t : Bool) : SlotMeasure (Label b×Label c) :=
  (1/2:ℝ) • (wordLaw w b c s t 0+wordLaw w b c s t 1)

private theorem quadratic_order {A : Type} [Fintype A] (K W : SlotMeasure A)
    (hK : ∀ F G,reservedCut.form K F G=reservedCut.form K G F)
    (hW : ∀ F G,reservedCut.form W F G=reservedCut.form W G F)
    (h : ∀F,|reservedCut.form W F F|≤reservedCut.form K F F) :
    reservedCut.Positive (K+W) ∧ reservedCut.Positive (K-W) := by
  constructor
  · constructor
    · intro F G
      change reservedCut.form K F G+reservedCut.form W F G=reservedCut.form K G F+reservedCut.form W G F
      rw [hK F G,hW F G]
    · intro F
      change 0≤reservedCut.form K F F+reservedCut.form W F F
      have hb := (neg_le_abs (reservedCut.form W F F)).trans (h F)
      linarith only [hb]
  · constructor
    · intro F G
      change reservedCut.form K F G-reservedCut.form W F G=reservedCut.form K G F-reservedCut.form W G F
      rw [hK F G,hW F G]
    · intro F
      exact sub_nonneg.mpr ((le_abs_self _).trans (h F))

theorem reflection_order (w : Target.Weil) (b c : Blk) (s t : Bool) :
    let M := (κHQ (classIndex s t):ℝ) • pairDiagonal w b c s t
    reservedCut.Positive (M+reflectionLaw w b c s t) ∧ reservedCut.Positive (M-reflectionLaw w b c s t) := by
  apply quadratic_order
  · intro F G
    let m:=jointHalfWeight w b c s t
    change (κHQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw m) F G=
      (κHQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw m) G F
    simp only [reservedCut.form_diagonalLaw,mul_comm (F _) (G _)]
  · intro F G
    change (1/2:ℝ)*(reservedCut.form (wordLaw w b c s t 0) F G+reservedCut.form (wordLaw w b c s t 1) F G)=
      (1/2:ℝ)*(reservedCut.form (wordLaw w b c s t 0) G F+reservedCut.form (wordLaw w b c s t 1) G F)
    rw [word_symmetry w b c s t 0 F G,word_symmetry w b c s t 1 F G]
  · intro F
    change |(1/2:ℝ)*(reservedCut.form (wordLaw w b c s t 0) F F+reservedCut.form (wordLaw w b c s t 1) F F)|≤
      (κHQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw (jointHalfWeight w b c s t)) F F
    rw [word_quadratic,word_quadratic,reservedCut.form_diagonalLaw,joint_expectation]
    simp only [←pow_two]
    have h:=two_chamber_cap w s t (fun x y=>F (combine x y))
    simpa only [div_eq_inv_mul,mul_one] using h

variable {E : Type} [Fintype E] [DecidableEq E]

theorem native_reflected_exterior (w : Target.Weil) (b c : Blk) (s t : Bool)
    (ON O : SlotMeasure E) (hO : reservedCut.Bracket ON O ON) (h₅ : slotPush (slotEquiv 1) O=O)
    (G : (∀j,pairFam (Label b×Label c) E j)→ℝ) :
    |jointEnergy (wordLaw w b c s t 0) O G|≤(κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal w b c s t) ON G := by
  have h1 : jointEnergy (wordLaw w b c s t 1) O G=jointEnergy (wordLaw w b c s t 0) O G := by
    rw [word_slotPush w b c s t 1]
    exact jointEnergy_slotPush (slotEquiv 1) (wordLaw w b c s t 0) O h₅ G
  have hR:=jointEnergy_P5 reservedCut hO G (reflection_order w b c s t).1 (reflection_order w b c s t).2
  simp only [reflectionLaw,energy_smul,energy_add,h1,show ∀u:ℝ,(1/2)*(u+u)=u by intros;ring] at hR
  exact hR

theorem pair_reflected_total (w : Target.Weil) (b c : Blk) (s t : Bool) {α β : ℝ} (ha : 0≤α) (hd : 0≤β)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) (hb : Arm w b s α Z) (hc : Arm w c t β W)
    (ON O : SlotMeasure E) (hO : reservedCut.Bracket ON O ON) (h₅ : slotPush (slotEquiv 1) O=O)
    (G : (∀j,pairFam (Label b×Label c) E j)→ℝ) :
    |jointEnergy (binary Z W) O G| ≤
      ((κHQ (classIndex s t):ℝ)*(α*β)+remPolynomial b c α β)*jointEnergy (pairDiagonal w b c s t) ON G := by
  let X:=jointEnergy (binary Z W) O G
  let Y:=(α*β)*jointEnergy (wordLaw w b c s t 0) O G
  have hY : |Y|≤(α*β)*((κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal w b c s t) ON G) := by
    dsimp only [Y]
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha hd)]
    exact mul_le_mul_of_nonneg_left (native_reflected_exterior w b c s t ON O hO h₅ G) (mul_nonneg ha hd)
  have hR:=pair_remainder w b c s t α β Z W hb hc ON O hO G
  change |X-Y|≤_ at hR
  calc |X|=|Y+(X-Y)| := by ring_nf
       _ ≤ |Y|+|X-Y| := abs_add_le ..
       _ ≤ _ := add_le_add hY hR
       _ = _ := by ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
