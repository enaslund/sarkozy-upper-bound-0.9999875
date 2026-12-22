module

public import Supplement.PhysicalUpperLineDensePositive

/-! The normalized, uncorrected LE and EL pair laws on the physical
eighteen-site half charts. Their support has the actual merge queries. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.SpectralC
open Rename Sarkozy.UpperComparison

variable {p : ℕ} [Fact p.Prime]

noncomputable def rawPair (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (hp3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) :
    FiniteLaw ((I → ZMod p) × (I → ZMod p)) where
  weight pair := (halfLaw hn).weight pair.1 * (halfLaw hn).weight pair.2 *
    Kdense (halfLaw hn) (fun i j => (component v a i j : ℝ)) pair.1 pair.2
  nonneg pair := mul_nonneg (mul_nonneg ((halfLaw hn).nonneg _) ((halfLaw hn).nonneg _))
    (div_nonneg (component_nonneg v a _ _) (component_normalizer_pos v a hp hp3 w hn).le)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Kdense, ←mul_div_assoc, ←sum_div]
    exact div_self (component_normalizer_pos v a hp hp3 w hn).ne'

variable {v : Fin 3} {a : Fin 4} {hp : P3 ≤ p} {hp3 : p%4=3} {w : WeilBound (ZMod p)}
  {hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty}

/-- Positive raw weight accepts each actual query for every changed pattern. -/
theorem rawPair_query (φ : pattern (LineSwap.state (isRL v))) (hc : upperFate (ordinary _ φ)=.changed)
    {x y : I → ZMod p} (h : (rawPair v a hp hp3 w hn).weight (x,y) ≠ 0)
    {i j : I} {k : Chamber}
    (hi : endAt _ φ false k = vertex (isRL v) i 0) (hj : endAt _ φ true k = vertex (isRL v) j 1) :
    quadraticChar (ZMod p) (y j - x i) = 1 := by
  have hq : six (isRL v) i j = true := (six_queries _ φ hc i j).trans (decide_eq_true ⟨k,hi,hj⟩)
  exact component_support v a i j (Bool.and_eq_true_iff.mp hq).1 (fun hz => h (by simp [rawPair,Kdense,hz]))

/-- Simultaneous affine maps with square multiplier preserve the raw pair. -/
theorem rawPair_affine (b c : ZMod p) (hb : quadraticChar (ZMod p) b = 1) (x y : I → ZMod p) :
    (rawPair v a hp hp3 w hn).weight (affLab b c x,affLab b c y) =
    (rawPair v a hp hp3 w hn).weight (x,y) := by
  have b0 := ne_zero_of_quadraticChar_eq_one hb
  have same (u z : ZMod p) : b*u+c=b*z+c ↔ u=z := by simp [b0]
  have chi (u z : ZMod p) : quadraticChar (ZMod p) ((b*z+c)-(b*u+c)) = quadraticChar (ZMod p) (z-u) := by
    rw [show (b*z+c)-(b*u+c)=b*(z-u) by ring,map_mul,hb,one_mul]
  have chart := chart_affine hn b c
  have sq := (quadraticChar_one_iff_isSquare b0).mp hb
  change (halfLaw hn).weight (affLab b c x) * (halfLaw hn).weight (affLab b c y) * _ = _
  rw [chart x b0 sq,chart y b0 sq]
  simp only [rawPair, Kdense, Hdense, affLab, ne_eq, same, chi]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
