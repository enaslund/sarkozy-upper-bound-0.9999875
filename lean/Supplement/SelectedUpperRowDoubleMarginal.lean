module

public import Supplement.SelectedUpperRowDoubleVariance
public import Supplement.SelectedUpperRowDoubleTilted
public import Supplement.SelectedUpperRowOrdinaryEdgeLaw

/-! The true normalized ordinary matching-field marginal at the 310 selected prices. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Peyre Sarkozy.Labellings Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockRows Sarkozy.UpperRecords

variable {p : ℕ} [Fact p.Prime]

theorem first_raw (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    nrm μ (fun x => kone μ (Coll.rawKer sign) x - 1) ≤ 21*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have h := PartVLaws.nrm_le_of_abs_le μ _ (show 0≤2000*r^2 by positivity)
    (raw_error hp h3 W M hM μ hμ)
  have hv := product_variance hp h3 W M hM μ hμ
  let a := fun x => kone μ (Coll.rawKer sign) x-allDensity x
  let b := fun x : Fin 6 → ZMod p => allDensity x-1
  have heq : (fun x => kone μ (Coll.rawKer sign) x-1) = fun x => a x+b x := funext fun x => by
    dsimp only [a,b]; ring
  rw [heq]
  apply (Cuts.nrm_add_le μ a b).trans
  change nrm μ a ≤ 2000*r^2 at h
  change nrm μ b ≤ 20*r at hv
  change nrm μ a+nrm μ b ≤ 21*r
  nlinarith only [h,hv,mul_le_mul_of_nonneg_right hr hr0]

theorem first_moments (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    let d := 21*(√(p:ℝ))⁻¹
    let K := Coll.rawKer (F:=ZMod p) sign
    |RowsA.mass μ K - 1| ≤ d ∧ nrm μ (cen μ (kone μ K))≤d := by
  intro d K
  have h := first_raw hp h3 W M hM μ hμ
  constructor
  · rw [RowsA.mass,kf_one_one,← μ.expect_const 1,← FiniteLaw.expect_sub]
    exact (Cuts.abs_expect_le_nrm μ _).trans h
  · have eq : cen μ (kone μ K) = cen μ (fun x => kone μ K x-1) := by
      funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]
    exact (RowsA.nrm_cen_le _ _).trans h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem marginal_gates : ∀ k : Fin 310, 22≤((entry k).prices true .E).marginal := by decide +kernel

theorem physical_marginal (k : Fin 310) (hp : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (n : TailNonempty p) (b : OrdinaryEdge.X p) (hb : (nuOf (OrdinaryEdge.E n)).weight b≠0) :
    nrm (nubOf (OrdinaryEdge.E n) b) (fun x => kone (nubOf (OrdinaryEdge.E n) b)
      (foldUnit (OrdinaryEdge.E n) (OrdinaryEdge.F n) b) x-1) ≤ (((entry k).prices true .E).marginal:ℝ)*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let μ := OrdinaryEdge.pinnedLaw n b
  let K := Coll.rawKer (F:=ZMod p) sign
  have hp0 := (RowFoldE.band_prices k).1.trans hp
  have hp18 : 18≤p := by omega
  have hw (x) : μ.weight x=if x∈tuples (univ.image b) then ((tuples (univ.image b)).card:ℝ)⁻¹ else 0 := by
    simpa only [one_div] using OrdinaryEdge.pinned_weight hp18 n b hb x
  have hm := first_moments hp0 h3 W (univ.image b)
    (card_image_le.trans (by decide : (univ : Finset OrdinaryEdge.Q).card≤6)) μ hw
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp0
  have hr0 : 0≤r := by dsimp only [r]; positivity
  have hh := RowsA.nrm_dens1_sub_one μ K hm.1 (by change 21*r<1; linarith) hm.2
  apply OrdinaryEdge.marginal_transfer hp18 n b hb
  change nrm μ (fun x => kone μ (fun x y => K x y/kf μ K (fun _ => 1) (fun _ => 1)) x-1) ≤ _
  have heq : (fun x => kone μ (fun x y => K x y/kf μ K (fun _ => 1) (fun _ => 1)) x-1) =
      (fun x => RowsA.dens1 μ K x-1) := by
    funext x
    simp only [RowsA.dens1,RowsA.mass,kone,←mul_div_assoc,←sum_div]
  rw [heq]
  apply hh.trans
  have hgate : (22:ℝ)≤((entry k).prices true .E).marginal := by exact_mod_cast marginal_gates k
  apply le_trans _ (mul_le_mul_of_nonneg_right hgate hr0)
  rw [div_le_iff₀ (by change 0<1-21*r; linarith)]
  change 21*r ≤ 22*r*(1-21*r)
  nlinarith only [mul_le_mul_of_nonneg_right hr hr0,hr0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
