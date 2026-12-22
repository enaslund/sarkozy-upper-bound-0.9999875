module

public import Sarkozy.ClassData.Residuals
public import Sarkozy.Envelopes.Averaging

/-! The two equal-colour and two opposite-colour matching-pair witnesses
of §23, using the finite chamber action on the labelled matching charts. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset ClassData

def aligned : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 496982944619347263290681313618320226347263290680816635375607/500000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 100000000023069874287341471086084842069874287341371086084819/100000000000000000000000000000000000000000000000000000000000
  | 1, 0 => 100000000023069874287341471086084842069874287341371086084819/100000000000000000000000000000000000000000000000000000000000
  | 1, 1 => 251517685573175746190291474163364542175746190291222645678969/250000000000000000000000000000000000000000000000000000000000
  | _, _ => 0

def cross : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 683012701892266559167526238247142663266559167525555234440771/500000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 499999752694061159980080341489143213061159980079841489390519/500000000000000000000000000000000000000000000000000000000000
  | 1, 0 => 500000247306061160535193536190341513061160535193036190094207/500000000000000000000000000000000000000000000000000000000000
  | 1, 1 => 366025403784910797819779159975058237910797819778793949654453/500000000000000000000000000000000000000000000000000000000000
  | _, _ => 0

/-- The witness in the physical order of its two blocks. -/
def weight (a b : Bool) (x y : Fin 3) : ℚ :=
  if a=b then aligned x y else if a then cross y x else cross x y

def eps : Fin 3 → Fin 3 := ![0,2,1]

/-- The six common chamber permutations, conjugated by (12) on an E₁ chart. -/
def act (s : Bool) (k : Fin 6) (x : Fin 3) : Fin 3 :=
  let p : Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] k
  if s then eps (p (eps x)) else p x

def chamberWeight (a b : Bool) (x y : Fin 3) : ℚ :=
  (∑ k,weight a b (act a k x) (act b k y))/6

def gammaQ : ℚ := 1 + 1/19951586

def classIndex (a b : Bool) : ℕ := if a=b then 12 else 13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Complementary active masks support both signs of the paired matching star.
The chamber norm uses the fixed lower-rounded printed invariant cap. -/
theorem exact_pair :
    (∀ a b x y, 0 ≤ weight a b x y) ∧
    (∀ a b (x y : Fin 2), 1 ≤ weight a b x.castSucc y.castSucc *
      weight a b ((1-x).castSucc) ((1-y).castSucc)) ∧
    (∀ a b x y, gammaQ^2*chamberWeight a b x y ≤ capQ (classIndex a b)) := by decide +kernel

theorem chamberWeight_nonneg (a b : Bool) (x y : Fin 3) : 0 ≤ chamberWeight a b x y :=
  div_nonneg (sum_nonneg fun k _ => exact_pair.1 a b (act a k x) (act b k y)) (by norm_num)

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
