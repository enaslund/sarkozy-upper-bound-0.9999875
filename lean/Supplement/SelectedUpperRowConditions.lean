module

public import Supplement.SelectedUpperRowLayerMiddleVerified
public import Supplement.SelectedUpperRowEdgeMiddle
public import Supplement.SelectedUpperRowLayerEdgeMiddle
public import Supplement.SelectedUpperRowTwinMatchTailVerified
public import Supplement.SelectedReservedLowJoint
public import Supplement.SelectedOrdinaryBaseVerified
public import Supplement.SelectedFoldLowVerified

public import Supplement.SelectedOrdinaryMarginalVerified

/-! The ordinary two-layer L marginal below its verified cutoff is the remaining
physical input on a selected prime. The matching, folded and coupled operators
are proved for all selected primes and both ordinary geometries. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

/-- The joint lower form and matching covariance used by the historical row packet. -/
structure JointMatching (p : ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (E F : FiniteLaw (Fin 3 → X)) (v : Row) (h : ℚ) : Prop where
  joint : JointEstimate p E F v
  matching : ∀ b, (nuOf E).weight b ≠ 0 → FormBound (nubOf E b) (matchCov (kernelOf E E b))
    (min (v.cE:ℝ) (h:ℝ)*(Real.sqrt p)⁻¹)

/-- The individual folded covariance accompanies the joint and matching bounds. -/
structure OrdinaryOperators (p : ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (E F : FiniteLaw (Fin 3 → X)) (v : Row) (h : ℚ) : Prop extends JointMatching p E F v h where
  fold : ∀ b, (nuOf E).weight b ≠ 0 → FormBound (nubOf E b)
    (foldCov (nubOf E b) (foldUnit E F b)) ((v.cF:ℝ)*(Real.sqrt p)⁻¹)

/-- The ordinary F matching entry in the historical Weil-only row packet. -/
structure OrdinaryFoldRow (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop where
  matching : let E := rowLaw2 (tailFieldLaws p n) .E rfl .F
             ∀ b, (nuOf E).weight b ≠ 0 → FormBound (nubOf E b) (matchCov (kernelOf E E b))
               (min (((entry k).prices true .F).cE:ℝ) ((bandOrd k .F).h:ℝ)*(Real.sqrt p)⁻¹)

def OperatorRow (k : Fin 310) (f : FieldTy) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop :=
  let E := rowLaw2 (tailFieldLaws p n) .E rfl f
  let F := rowLaw2 (tailFieldLaws p n) .F rfl f
  OrdinaryOperators p E F ((entry k).prices true (toFType f)) (bandOrd k f).h

/-- The normalized first marginal of the folded conditional law, measured in the
matching law at every middle point of positive matching weight. -/
def OrdinaryLayerMarginal (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop :=
  let E := rowLaw2 (tailFieldLaws p n) .E rfl .L
  let F := rowLaw2 (tailFieldLaws p n) .F rfl .L
  ∀ b, (nuOf E).weight b ≠ 0 → nrm (nubOf E b)
    (fun x => kone (nubOf E b) (foldUnit E F b) x-1) ≤
      (((entry k).prices true .L).marginal:ℝ)*(Real.sqrt p)⁻¹

/-- The historical operator and marginal packet for one ordinary L row. -/
structure OrdinaryLayerRow (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop where
  operators : OperatorRow k .L n
  marginal : OrdinaryLayerMarginal k n

def ReservedLayerRow (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop :=
  let E := rowLaw1 (tailFieldLaws p n) .E rfl .L
  let F := rowLaw1 (tailFieldLaws p n) .F rfl .L
  JointEstimate p E F ((entry k).prices false .L)

structure ThreeGeometries (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop where
  ordinaryFold : OrdinaryFoldRow k n
  ordinaryLayer : OrdinaryLayerRow k n
  reservedLayer : ReservedLayerRow k n

theorem bandNonempty (k : Fin 310) {p : ℕ} [Fact p.Prime] (lo : (bandOf k).1 ≤ p)
    (w : WeilBound (ZMod p)) : TailNonempty p := by
  apply tailNonempty_explicit p w
  exact_mod_cast (by norm_num : 81*10^12 ≤ 10^14).trans ((RowFoldE.band_prices k).1.trans lo)

/-- The historical Weil-only packet takes ordinary F matching and the reserved L joint form on bounded ranges. -/
structure BoundedThreeGeometries (k : Fin 310) {p : ℕ} [Fact p.Prime] (n : TailNonempty p) : Prop where
  ordinaryFold : p < Twin.MatchTail.cutoff → OrdinaryFoldRow k n
  ordinaryLayer : OrdinaryLayerRow k n
  reservedLayer : p < 10^24 → ReservedLayerRow k n

theorem ThreeGeometries.restrict {k : Fin 310} {p : ℕ} [Fact p.Prime] {n : TailNonempty p}
    (H : ThreeGeometries k n) : BoundedThreeGeometries k n :=
  ⟨fun _ => H.ordinaryFold,H.ordinaryLayer,fun _ => H.reservedLayer⟩

theorem BoundedThreeGeometries.complete {k : Fin 310} {p : ℕ} [Fact p.Prime] {n : TailNonempty p}
    (H : BoundedThreeGeometries k n) (lo : (bandOf k).1 ≤ p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) : ThreeGeometries k n := by
  have f : OrdinaryFoldRow k n := by
    by_cases h : p < Twin.MatchTail.cutoff
    · exact H.ordinaryFold h
    · exact ⟨Twin.MatchTail.selected k (Nat.le_of_not_gt h) h3 W n⟩
  refine ⟨f,H.ordinaryLayer,?_⟩
  by_cases hp : p < 10^24
  · exact H.reservedLayer hp
  · exact LayerFold.Joint.Certificate.reserved_above k lo (Nat.le_of_not_gt hp) h3 W n

/-- The cutoff-limited historical packet reconstructs the prime residuals from Weil and the two-variable input. -/
def WeilOnlyRows (k : Fin 310) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p%4=3 → ∀ lo : (bandOf k).1 ≤ p, p < (bandOf k).2 →
    ∀ w : WeilBound (ZMod p), BoundedThreeGeometries k (bandNonempty k lo w)

/-- A full historical row supplies the cutoff-limited hypotheses. -/
theorem WeilOnlyRows.ofThreeGeometries {k : Fin 310}
    (H : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → ∀ lo : (bandOf k).1 ≤ p, p < (bandOf k).2 →
      ∀ w : WeilBound (ZMod p), ThreeGeometries k (bandNonempty k lo w)) : WeilOnlyRows k :=
  fun p _ h3 lo hi W => (H p h3 lo hi W).restrict

theorem WeilOnlyRows.toPrimeResidualRows {k : Fin 310} (H : WeilOnlyRows k) (TV : Target.TwoVariable) : PrimeResidualRows k := by
  intro f hf p _ h3 lo hi W h20 n
  have rows := (H p h3 lo hi W).complete lo h3 W
  have ord : OperatorRow k f n := by
    cases f with
    | E => exact (hf rfl).elim
    | F => exact ⟨⟨Twin.Joint.selected k lo h3 W n,rows.ordinaryFold.matching⟩,Twin.Fold.selected k lo h3 W n⟩
    | L => exact rows.ordinaryLayer.operators
  refine ⟨⟨?_, ?_, ord.fold, fun _ => ord.matching, ord.joint⟩, ?_⟩
  · intro _
    cases f with
    | E => exact (hf rfl).elim
    | F => exact EdgeWalk.selected k lo h3 W TV n
    | L => exact LayerEdgeWalk.selected k lo h3 W TV n
  · cases f with
    | E => exact (hf rfl).elim
    | F => exact Twin.selected k lo h3 W n
    | L => exact rows.ordinaryLayer.marginal
  · rintro rfl
    exact ⟨fun _ => LayerFold.Middle.selected k lo h3 W TV n, LayerFold.Marginal.selected k lo h3 W n,
      LayerFold.selected k lo h3 W n, (fun h => by cases h), rows.reservedLayer⟩

/-- All other inequalities are kept at their original constants. Thus any
packet of the preceding estimates also gives the three named rows. -/
theorem WeilOnlyRows.ofResidual {k : Fin 310} (H : PrimeResidualRows k) : WeilOnlyRows k := by
  intro p _ h3 lo hi W
  let n := bandNonempty k lo W
  have h20 : (2:ℝ)^20 ≤ p := by
    exact_mod_cast (by norm_num : 2^20 ≤ 10^14).trans ((RowFoldE.band_prices k).1.trans lo)
  have ord (f : FieldTy) (hf : f≠.E) : OperatorRow k f n := by
    have o := (H f hf p h3 lo hi W h20 n).1
    exact ⟨⟨o.joint,o.matching rfl⟩,o.fold⟩
  have l := (H .L (by decide) p h3 lo hi W h20 n).2 rfl
  exact ThreeGeometries.restrict ⟨⟨(ord .F (by decide)).matching⟩,⟨ord .L (by decide),(H .L (by decide) p h3 lo hi W h20 n).1.marginal⟩,l.joint⟩


/-- Only the ordinary L marginal at selected primes below the proved cutoff is supplied. -/
def Rows (k : Fin 310) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p%4=3 → ∀ lo : (bandOf k).1 ≤ p, p < (bandOf k).2 →
    ∀ w : WeilBound (ZMod p), p < OrdinaryLayer.Marginal.floor → OrdinaryLayerMarginal k (bandNonempty k lo w)

theorem WeilOnlyRows.toRows {k : Fin 310} (H : WeilOnlyRows k) : Rows k :=
  fun p _ h3 lo hi W _ => (H p h3 lo hi W).ordinaryLayer.marginal

theorem Rows.toWeilOnlyRows {k : Fin 310} (H : Rows k) (weil : Target.Weil) (moving : Target.MovingRoot) : WeilOnlyRows k := by
  intro p _ h3 lo hi W
  let n := bandNonempty k lo W
  have marginal : OrdinaryLayerMarginal k n := by
    by_cases low : p < OrdinaryLayer.Marginal.floor
    · exact H p h3 lo hi W low
    · exact OrdinaryLayer.Marginal.selected k (Nat.le_of_not_gt low) h3 W weil moving n
  have ordinary : OrdinaryLayerRow k n :=
    ⟨⟨⟨OrdinaryLayer.Base.selected_joint k lo h3 W weil moving n,
       OrdinaryLayer.Base.selected_matching k lo h3 W weil moving n⟩,
       OrdinaryLayer.Base.selected_fold k lo h3 W weil moving n⟩,marginal⟩
  exact ⟨fun _ => ⟨Twin.MatchLow.selected k lo h3 W moving n⟩,ordinary,fun _ =>
    LayerFold.Joint.Certificate.reserved_all k lo h3 W moving n⟩

theorem Rows.toPrimeResidualRows {k : Fin 310} (H : Rows k) (TV : Target.TwoVariable)
    (weil : Target.Weil) (moving : Target.MovingRoot) : PrimeResidualRows k :=
  (H.toWeilOnlyRows weil moving).toPrimeResidualRows TV

theorem Rows.ofThreeGeometries {k : Fin 310}
    (H : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → ∀ lo : (bandOf k).1 ≤ p, p < (bandOf k).2 →
      ∀ w : WeilBound (ZMod p), ThreeGeometries k (bandNonempty k lo w)) : Rows k :=
  (WeilOnlyRows.ofThreeGeometries H).toRows

theorem rows_of_primeResidualRows {k : Fin 310} (H : PrimeResidualRows k) : Rows k :=
  (WeilOnlyRows.ofResidual H).toRows

/-- A historical prime-residual packet gives the published hypotheses. -/
theorem Rows.ofResidual {k : Fin 310} (H : PrimeResidualRows k) : Rows k :=
  rows_of_primeResidualRows H

end Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange
