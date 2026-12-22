module

public import Supplement.MiddleFoldInfluenceGeometry
public import Supplement.MiddleFoldInfluencePrices
public import Sarkozy.InfluenceGlue.PinnedInfluence
public import Sarkozy.Labellings.TargetBridge

/-! The two-layer folded correlation at the selected middle prices, from the
signed-extension counts and the influence matrix of the pinned fold graph. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldInfluence

open Finset Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows Sarkozy.Peyre Sarkozy.Influence

local notation "G" => Influence.ofLabellings (Sarkozy.Labellings.foldGraph (Fin 2))
local notation "F" => Influence.free (chamber 1)

variable {p : ℕ} [Fact p.Prime]

/-- At every supported middle pin, the influence bound on the two outer
chambers is below the selected two-layer price. -/
theorem graph_correlation (hW : Labellings.WeilBound (ZMod p)) (i : Fin 33) (hp : pieceStart i ≤ p)
    (hi : (Influence.injLabellings G p).Nonempty) (b : Fin 2 → ZMod p)
    (hpin : 0 < prob (Influence.graphLaw G p hi) (pinEvent (chamber 1) (pin b))) :
    maxCorr (Peyre.condLaw (Influence.graphLaw G p hi) (pinEvent (chamber 1) (pin b)) hpin)
      (fun ω (v : chamber 0) => ω v) (fun ω (v : chamber 2) => ω v) ≤
        (foldCoeff i .two : ℝ) * (√(p:ℝ))⁻¹ := by
  let r := rp p
  let w := omega₂ p
  let E := influence G p w
  obtain ⟨hw0,hw1,hrow,hcross⟩ := row_prices i hp
  obtain ⟨hcounts,hconn⟩ := count_prices i hp
  have h36 : 36 < pieceStart i := by exact_mod_cast BlockAdapter.pieceStart_gt_36 i
  have hcard : Fintype.card Vertex = 6 := by decide
  have hce : CountErrors G p F w (1/2) :=
    countErrors_of_weil G hW F hw0 hw1 (by norm_num) (by norm_num)
      (fun t ht => by simpa only [hcard, Nat.cast_ofNat] using hcounts t (ht.trans maxDeg_free))
      (fun t ht => by
        have ht' : t ≤ 3 := ht.trans (Nat.succ_le_succ maxDeg_free)
        simpa only [hcard, Nat.reduceMul, Nat.cast_ofNat] using hconn t ht')
  have hr : 0 ≤ r := rp_nonneg _
  have hrad : r ≤ 1/4000 := (radius_le i hp).2
  have he0 : 0 ≤ 5*r := by positivity
  have he1 : 5*r < 1 := by linarith
  have hc0 : 0 ≤ (4+5*r)*r := by positivity
  obtain ⟨hf,hL,hR⟩ := row_bounds p w
  have hE : OpBound F F E (5*r) := influence_opBound G p (by linarith : -1 ≤ w) F he0
    (fun u hu => (hf u hu).le.trans hrow)
  have hcrossE : OpBound (chamber 0) (chamber 2) E ((4+5*r)*r) := by
    have H := opBound_schur (R := chamber 0) (C := chamber 2)
      (influence_nonneg G p (by linarith : -1 ≤ w)) hc0 hc0
      (fun u hu => (hL u hu).le.trans hcross) (fun v hv => (hR v hv).le.trans hcross)
    rwa [Real.sqrt_mul_self hc0] at H
  obtain ⟨Q,hQ⟩ := exists_inverse F E he0 he1 hE
  have H := InfluenceGlue.middle_negative_b_odd (by omega) G hi (chamber 1) (pin b) hce
    he0 he1 hE Q hQ (chamber 1) (pin b) ⟨Subset.rfl,fun _ _ => rfl⟩ hpin
    (chamber 0) (chamber 2) chamber_zero_free chamber_two_free chambers_disjoint hc0 hcrossE
  exact (H.trans (min_le_right _ _)).trans (schur_price i hp)

/-- The two-layer folded physical conditional correlation at every selected
prime. The standing counts use the global Weil input already present in the paper's theorem. -/
theorem physical_correlation (hW : Target.Weil) (i : Fin 33) (h3 : p % 4 = 3) (hp : pieceStart i ≤ p)
    (hE : (Labellings.injLabellings (ZMod p) (Labellings.matchGraph (Fin 2))).Nonempty)
    (hF : (Labellings.injLabellings (ZMod p) (Labellings.foldGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hb : (nuOf (primeLaw p (Labellings.matchGraph (Fin 2)) hE)).weight b ≠ 0) :
    maxCorr (BlockRows.condLaw (primeLaw p (Labellings.foldGraph (Fin 2)) hF) b) Prod.fst Prod.snd ≤
      (foldCoeff i .two:ℝ) * (√(p:ℝ))⁻¹ := by
  have hi := graph_nonempty hF
  have hbF := (primeMid_two p h3 hE hF b).trans_ne hb
  have hpin := pin_pos hF b hbF hi
  rw [corr_eq hF b hbF hi hpin]
  exact graph_correlation (Labellings.weilBound_of_target hW p (by omega)) i hp hi b hpin

end Sarkozy.RecordInduction.MiddleRow.FoldInfluence
