module

public import Supplement.SharpFirstModels
public import Sarkozy.DensityChain2.PaperData

/-! Coordinates for the sharp square-step model. The ordered pair of sharp
and spectator labels is the CRT residue on all changed atoms. The tail
atoms of the physical first stage carry only the reference piece. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.Functional
  Sarkozy.FourierArithmetic Sarkozy.Structured

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)

local notation "D" => F.toData
local notation "m" => crtModuli paperM0 (paperAtomMap blockOf) paperTail

def firstStagePrefixModulus (blockOf : PaperJ0 → Bk) : ℕ :=
  ∏ β, blockModulus paperM0 (paperAtomMap blockOf) β

theorem tail_not_changed (L : ℕ) (f : ∀ b, CPiece D L b) (j : PaperJt L) :
    Sum.inr j ∉ termAtoms D L f := by
  have hx (a : CPiece D L (.inr j)) : cpieceIsMu D L (.inr j) a = true := by
    rcases a with (_ | t) | ⟨t,_⟩
    · rfl
    · exact nomatch t
    · exact nomatch t
  simp only [termAtoms, mem_filter, mem_univ, true_and, hx, Bool.true_eq_false, not_false_eq_true]

private theorem prefixProductBound {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    [DecidableEq T] (p : I → ℕ) (t : T → ℕ) (hp : ∀ i, 1 ≤ p i) (S : Finset (I ⊕ T))
    (hS : ∀ j, Sum.inr j ∉ S) : ∏ b ∈ S, Sum.elim p t b ≤ ∏ i, p i := by
  let n := Sum.elim p (fun _ : T => 1)
  calc
    _ = ∏ b, if b ∈ S then Sum.elim p t b else 1 := (Finset.prod_ite_mem_eq S _).symm
    _ ≤ ∏ b, n b := by
      apply Finset.prod_le_prod
      intro b _
      rcases b with i | j
      · split_ifs
        · exact le_rfl
        · exact hp i
      · rw [ite_eq_right (hS j)]
        exact le_rfl
    _ = _ := by simp [n, Fintype.prod_sum_type]

theorem sharpModulus_le (L : ℕ) (f : ∀ b, CPiece D L b) :
    ∏ b ∈ termAtoms D L f, m L b ≤ firstStagePrefixModulus blockOf :=
  prefixProductBound (blockModulus paperM0 (paperAtomMap blockOf)) (paperTail L)
    (fun β => Nat.one_le_iff_ne_zero.mpr (NeZero.ne (blockModulus paperM0 (paperAtomMap blockOf) β)))
    (termAtoms D L f) (tail_not_changed F L f)

/-- The square step is bounded uniformly in the outer scale. -/
theorem sharpStep_le (L : ℕ) (f : ∀ b, CPiece D L b) :
    stepR (m L) (termAtoms D L f) 1 ≤ firstStagePrefixModulus blockOf ^ 2 := by
  rw [stepR, one_mul]
  exact (leastSquare_le_sq (prod_ne_zero_iff.mpr fun b _ => NeZero.ne (m L b))).trans
    (Nat.pow_le_pow_left (sharpModulus_le F L f) _)

noncomputable def sharpResidueEquiv (L : ℕ) (f : ∀ b, CPiece D L b) :
    (∀ b : {b // b ∈ termAtoms D L f}, ZMod (m L b.1)) ≃
      SharpLabels D L f × SpecLabels D L f :=
  (Equiv.piCongrRight (fun b : {b // b ∈ termAtoms D L f} =>
    crtAtomEquiv (paperAtomMap blockOf) (prefix_pairwise (paper_pairwise L)) L b.1)).trans
    (Equiv.piEquivPiSubtypeProd (fun b => b ∈ termSharp D L f) _)

noncomputable def sharpRepresentative (L : ℕ) (f : ∀ b, CPiece D L b)
    (q : SharpLabels D L f × SpecLabels D L f) : ResidueSpace (m L) :=
  fun b => if hb : b ∈ termAtoms D L f then (sharpResidueEquiv F L f).symm q ⟨b,hb⟩ else 0

private theorem crt_atom_int {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    [DecidableEq B] {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (m₀ : I → ℕ) [∀ i, NeZero (m₀ i)] (blk : I → B) (p : ∀ n, J n → ℕ)
    [∀ n j, NeZero (p n j)] (h₀ : Pairwise fun i j => (m₀ i).Coprime (m₀ j))
    (L : ℕ) (k : ℤ) (b : BlockAtom B J L) :
    crtAtomEquiv blk h₀ L b (k : ZMod (crtModuli m₀ blk p L b)) = blockResidue m₀ blk p L k b := by
  cases b with
  | inl β =>
    funext i
    change (ZMod.prodEquivPi (blockModuli m₀ blk β) (blockModuli_pairwise blk h₀ β)
      (k : ZMod (blockModulus m₀ blk β))) i = (k : ZMod (m₀ i.1))
    rw [ZMod.prodEquivPi_apply, map_intCast]
  | inr j => rfl

theorem sharpInFibre_iff (L : ℕ) (f : ∀ b, CPiece D L b) (k : ℤ)
    (q : SharpLabels D L f × SpecLabels D L f) :
    InFibre (m L) (termAtoms D L f) (sharpRepresentative F L f q) (0 : ZMod 1) k ↔
      termResidue D L f k = q := by
  let x (b : {b // b ∈ termAtoms D L f}) : ZMod (m L b.1) := k
  have hx : sharpResidueEquiv F L f x = termResidue D L f k := by
    apply Prod.ext <;> funext b <;> exact crt_atom_int paperM0 (paperAtomMap blockOf) paperTail (prefix_pairwise (paper_pairwise L)) L k b.1.1
  rw [← hx, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨_,he⟩
    funext b
    simpa only [sharpRepresentative, dite_eq_left b.2] using he b.1 b.2
  · intro he
    refine ⟨Subsingleton.elim _ _, fun b hb => ?_⟩
    simpa only [sharpRepresentative, dite_eq_left hb] using congrFun he ⟨b,hb⟩

private theorem cardTermLabels (L : ℕ) (f : ∀ b, CPiece D L b)
    (I : Fintype (SharpLabels D L f × SpecLabels D L f)) :
    @Fintype.card _ I = ∏ b ∈ termAtoms D L f, m L b := by
  have h := Fintype.card_congr (sharpResidueEquiv F L f)
  rw [Fintype.card_pi] at h
  simpa only [ZMod.card, prod_coe_sort] using h.symm

theorem sharpFibreDensity_eq (L : ℕ) (A : Finset ℤ) (hA : Admissible (blockScale*L) A)
    (f : ∀ b, CPiece D L b) (q : SharpLabels D L f × SpecLabels D L f) :
    fibreDensity (m L) (termAtoms D L f) (sharpRepresentative F L f q) (0 : ZMod 1)
      A 0 (blockScale * L) = termFibreDensity D L A f q := by
  classical
  unfold fibreDensity termFibreDensity fibreDensityOf
  rw [cardTermLabels F L f]
  simp only [one_mul, zero_add, inter_eq_left.mpr hA.1]
  have he : (A.filter (InFibre (m L) (termAtoms D L f) (sharpRepresentative F L f q) (0 : ZMod 1))) =
      A.filter (fun k => termResidue D L f k = q) := by
    ext k
    simp only [mem_filter, sharpInFibre_iff]
  rw [he]

end Sarkozy.RecordInduction.BlockClosing
