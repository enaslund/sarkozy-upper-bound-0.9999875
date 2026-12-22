module

public import Supplement.SelectedUpperRowInsertionOrders

/-! Middle-density comparison from ordered exposure of the two physical
graphs. The matching-law middle mass normalizes the fold middle density. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedMiddle
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open OrderedCounts MiddleRange

def price : Geometry → ℕ
  | .ordinaryFold => 14094
  | .ordinaryLayer => 3246600
  | .reservedLayer => 26154

/-- A sufficient middle-density price at any size in the upper bands. -/
noncomputable def radius (g : Geometry) (p : ℕ) : ℝ := (price g:ℝ)/(100*√(p:ℝ))

private theorem frame {p : ℕ} [Fact p.Prime] (hp : 10^14 ≤ p) (W : WeilBound (ZMod p))
    (f : FieldTy) (Λ Q : Type) [Fintype Λ] [DecidableEq Λ] [Fintype Q] [DecidableEq Q]
    (c : Q ≃ (toFType f).Obj × Λ)
    (nE : (injLabellings (ZMod p) (fieldGraph .E (toFType f) Λ)).Nonempty)
    (nF : (injLabellings (ZMod p) (fieldGraph .F (toFType f) Λ)).Nonempty)
    (E F : FiniteLaw (Fin 3 → Q → ZMod p))
    (eqE : E=(graphLaw _ nE).map (rowRead (Equiv.refl _) c))
    (eqF : F=(graphLaw _ nF).map (rowRead (Equiv.refl _) c)) (supp : GamSupported E F)
    (n : Fintype.card (Fin 3 × (toFType f).Obj × Λ) ≤ 36)
    {e g : ℕ} (oE : Order (@physicalCount .E (toFType f) Λ) (rowSet (Equiv.refl _) 1) e)
    (oF : Order (@physicalCount .F (toFType f) Λ) (rowSet (Equiv.refl _) 1) g)
    {ell : ℝ} (h : ((g+e:ℕ):ℝ)/(100*√(p:ℝ)) ≤ ell)
    (b : Q → ZMod p) (hb : (nuOf E).weight b ≠ 0) :
    Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  let q (a : ℕ) := Real.exp ((a:ℝ)/(100*√(p:ℝ)))
  have pE := countRatio hp W (fieldGraph .E (toFType f) Λ) n _ (physicalCount_eq .E (toFType f)) _ oE
  have pF := countRatio hp W (fieldGraph .F (toFType f) Λ) n _ (physicalCount_eq .F (toFType f)) _ oF
  have q0 : 0 < q g*q e := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have mid : (q g*q e)⁻¹ ≤ midDens E F b ∧ midDens E F b ≤ q g*q e := by
    rw [midDens_eq_ratio E F supp hb]
    apply RowCounts.mass_bounds _ _ q0 _ b hb
    have eF : nuOf F=(graphLaw _ nF).map (fun y => rowRead (Equiv.refl _) c y 1) := by
      rw [nuOf,eqF,map_map']; rfl
    have eE : nuOf E=(graphLaw _ nE).map (fun y => rowRead (Equiv.refl _) c y 1) := by
      rw [nuOf,eqE,map_map']; rfl
    rw [eF,eE]
    exact RowCounts.cross _ _ nF nE (readsSet_mid (Equiv.refl _) c) (frameEdges_row0 f Λ).feas_mid
      (Real.exp_nonneg _) (Real.exp_nonneg _) pF pE
  have upper : q g*q e ≤ Real.exp ell := by simpa [q,Nat.cast_add,add_div,Real.exp_add] using Real.exp_le_exp.mpr h
  rw [Real.exp_neg]
  exact ⟨(inv_anti₀ q0 upper).trans mid.1,mid.2.trans upper⟩

/-- Above these cutoffs, every one of the 310 printed prices covers the ordered count. -/
def bits : Geometry → ℕ
  | .ordinaryFold => 110
  | .ordinaryLayer => 106
  | .reservedLayer => 114

private def floorPrice (g : Geometry) : ℚ := (price g:ℚ)/(100*(2:ℚ)^(bits g/2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem gates : ∀ k : Fin 310, floorPrice .ordinaryFold ≤ ((entry k).prices true .F).ell ∧
    floorPrice .ordinaryLayer ≤ ((entry k).prices true .L).ell ∧
    floorPrice .reservedLayer ≤ ((entry k).prices false .L).ell := by decide +kernel

private theorem radius_le_floor {p : ℕ} (g : Geometry) (hp : 2^(bits g) ≤ p) : radius g p ≤ (floorPrice g:ℝ) := by
  have hs : (2:ℝ)^(bits g/2) ≤ √(p:ℝ) := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (by cases g <;> rfl : (2^(bits g/2))^2 = (2:ℕ)^bits g).trans_le hp
  unfold radius floorPrice
  push_cast
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith only [hs])

theorem ordinary_cutoff (k : Fin 310) (f : FieldTy) (hf : f≠.E) {p : ℕ} (hp : 2^(bits (ordinaryGeometry f)) ≤ p) :
    radius (ordinaryGeometry f) p ≤ (((entry k).prices true (toFType f)).ell:ℝ) := by
  apply (radius_le_floor _ hp).trans
  cases f with
  | E => exact (hf rfl).elim
  | F => exact_mod_cast (gates k).1
  | L => exact_mod_cast (gates k).2.1

theorem reserved_cutoff (k : Fin 310) {p : ℕ} (hp : 2^(bits .reservedLayer) ≤ p) :
    radius .reservedLayer p ≤ (((entry k).prices false .L).ell:ℝ) :=
  (radius_le_floor _ hp).trans ((Rat.cast_le (K:=ℝ)).mpr (gates k).2.2)

variable {p : ℕ} [Fact p.Prime]

theorem ordinary (f : FieldTy) (hf : f≠.E) (hp : 10^14≤p) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    {ell : ℝ} (bound : radius (ordinaryGeometry f) p ≤ ell) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl f
    let F := rowLaw2 (tailFieldLaws p n) .F rfl f
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  intro E F
  cases f with
  | E => exact (hf rfl).elim
  | F =>
    exact frame hp W .F _ _ (cTwo .F) _ _ E F (two0E_eq p n .F) (two0F_eq p n .F)
      ((tail_upperDatumHyp p W h20 n).two0 .F).supp (by decide +kernel) ordinaryFoldE ordinaryFoldF bound
  | L =>
    exact frame hp W .L _ _ (cTwo .L) _ _ E F (two0E_eq p n .L) (two0F_eq p n .L)
      ((tail_upperDatumHyp p W h20 n).two0 .L).supp (by decide +kernel) ordinaryLayerE ordinaryLayerF bound

theorem reserved (hp : 10^14≤p) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    {ell : ℝ} (bound : radius .reservedLayer p ≤ ell) :
    let E := rowLaw1 (tailFieldLaws p n) .E rfl .L
    let F := rowLaw1 (tailFieldLaws p n) .F rfl .L
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  intro E F
  exact frame hp W .L _ _ (cOne .L) _ _ E F (one0E_eq p n .L) (one0F_eq p n .L)
    ((tail_upperDatumHyp p W h20 n).one0 .L).supp (by decide +kernel) reservedLayerE reservedLayerF bound

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedMiddle
