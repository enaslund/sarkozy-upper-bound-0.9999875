module

public import Supplement.SelectedOrdinaryLayerBaseChange
public import Supplement.SelectedUpperRowOrdinaryLayerChart

/-! Simultaneous reflection of the two three-cycles and negation of the field labels
identify the right strict row with a left row at a reflected physical middle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.UpperRecords Sarkozy.PartV Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

def flip (i : I) : I := ![0,1,10,11,8,9,6,7,4,5,2,3] i
theorem flip_flip : ∀i,flip (flip i)=i := by decide
theorem flip_pin : ∀i j,pinSign (flip i) (flip j)= -pinSign i j := by decide +kernel
theorem flip_swap : ∀d i j,(matrix d) (flip i) (flip j)= -pinSwap (matrix d) i j := by decide +kernel

def refl (p : ℕ) : Flat p≃Flat p where
  toFun x i := -x (flip i)
  invFun x i := -x (flip i)
  left_inv x := funext fun i=>by simp only [flip_flip,neg_neg]
  right_inv x := funext fun i=>by simp only [flip_flip,neg_neg]

omit [Fact p.Prime] in
theorem refl_twice (x : Flat p) : refl p (refl p x)=x := (refl p).left_inv x

theorem refl_inj {b : Flat p} (hb : Function.Injective b) : Function.Injective (refl p b) := by
  intro i j eq
  change -b (flip i)= -b (flip j) at eq
  exact (flip_flip i).symm.trans ((congrArg flip (hb (neg_inj.mp eq))).trans (flip_flip j))

theorem sep (x y : Flat p) : (∀i j,refl p x i ≠ refl p y j) ↔ (∀i j,x i≠y j) := by
  constructor
  · intro h i j failure
    exact h (flip i) (flip j) (by change -x (flip (flip i))= -y (flip (flip j));simp only [flip_flip,failure])
  · intro h i j failure
    exact h (flip i) (flip j) (neg_inj.mp failure)

private theorem neg_product {R : Type*} [Ring R] (a v w : R) :
    (-a) * ((-v)-(-w)) = a*(v-w) := by
  rw [mul_sub,mul_sub,neg_mul_neg,neg_mul_neg]

private theorem link_pull (s t : Sign) (inv : ∀i j,t (flip i) (flip j)= -s i j) (x y : Flat p) :
    Links t (refl p x) (refl p y) → Links s x y := by
  intro H i j nz
  have h := H (flip i) (flip j) (inv i j ▸ neg_ne_zero.mpr nz)
  have eq : (t (flip i) (flip j):ZMod p)*(refl p y (flip j)-refl p x (flip i))=(s i j:ZMod p)*(y j-x i) := by
    change (t (flip i) (flip j):ZMod p)*(-y (flip (flip j))- -x (flip (flip i)))=_
    rw [inv,Int.cast_neg,flip_flip,flip_flip]
    change (-(s i j:ZMod p)) * ((-(y j))-(-(x i)))=(s i j:ZMod p)*(y j-x i)
    exact neg_product (s i j:ZMod p) (y j) (x i)
  simpa only [eq] using h

theorem links (s t : Sign) (inv : ∀i j,t (flip i) (flip j)= -s i j) (x y : Flat p) :
    Links t (refl p x) (refl p y) ↔ Links s x y := by
  constructor
  · exact link_pull s t inv x y
  · have back (i j : I) : s (flip i) (flip j)= -t i j := by
      have e:=inv (flip i) (flip j)
      rw [flip_flip,flip_flip] at e
      rw [e,neg_neg]
    simpa only [refl_twice] using link_pull t s back (refl p x) (refl p y)

theorem good {b : Flat p} (hb : Function.Injective b) (x : Flat p) :
    refl p x∈S (refl p b) ↔ x∈S b := by
  rw [row_mem (refl_inj hb),row_mem hb,sep,links _ _ flip_pin]
  apply and_congr_left
  intro _
  exact ⟨fun h=>by simpa only [refl_twice] using refl_inj h,refl_inj⟩

theorem mass {b : Flat p} (hb : Function.Injective b) : (S (refl p b)).card=(S b).card := by
  have sub : (S b).map (refl p).toEmbedding=S (refl p b) := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y,m,rfl⟩;exact (good hb y).mpr m
    · intro m
      exact ⟨refl p x,(good hb (refl p x)).mp (by simpa only [refl_twice] using m),refl_twice x⟩
  rw [←sub,card_map]

theorem wt (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (x : Flat p) :
    (Base.law hp W (refl_inj hb)).weight (refl p x)=(Base.law hp W hb).weight x := by
  change (if refl p x∈S (refl p b) then _ else 0)=(if x∈S b then _ else 0)
  simp only [good hb x,mass hb]

private theorem compatible (s : Sign) (x y : Flat p) :
    Coll.Compatible s x y ↔ (∀i j,x i≠y j) ∧ Links s x y := by
  refine and_congr_right fun _=>⟨fun f i j nz=>f (i,j) (mem_filter.mpr ⟨mem_univ _,nz⟩),
    fun f e h=>f e.1 e.2 (mem_filter.mp h).2⟩

theorem ker (d : Bool) (x y : Flat p) :
    Coll.rawKer (matrix d) (refl p x) (refl p y)=Coll.rawKer (pinSwap (matrix d)) x y := by
  rw [Coll.rawKer_indicator (matrix d) (signs d),Coll.rawKer_indicator _ (pinSwap_signs (signs d)),
    edges,edgesSwap]
  have same : Coll.Compatible (matrix d) (refl p x) (refl p y) ↔ Coll.Compatible (pinSwap (matrix d)) x y :=
    (compatible _ _ _).trans ((and_congr (sep x y) (links _ _ (flip_swap d) x y)).trans (compatible _ x y).symm)
  by_cases h : Coll.Compatible (matrix d) (refl p x) (refl p y)
  · rw [ite_eq_left h,ite_eq_left (same.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun e=>h (same.mpr e))]

theorem row (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) (x : Flat p) :
    kone (Base.law hp W (refl_inj hb)) (Coll.rawKer (matrix d)) (refl p x)=
    kone' (Base.law hp W hb) (Coll.rawKer (matrix d)) x := by
  unfold kone kone'
  rw [←Equiv.sum_comp (refl p) (fun y=>(Base.law hp W (refl_inj hb)).weight y*Coll.rawKer (matrix d) (refl p x) y)]
  exact sum_congr rfl (fun y _=>by rw [wt,ker,raw_swap_matrix])

theorem expectation (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (f : Flat p→ℝ) :
    (Base.law hp W hb).expect (fun x=>f (refl p x))=(Base.law hp W (refl_inj hb)).expect f := by
  unfold FiniteLaw.expect
  rw [←Equiv.sum_comp (refl p) (fun y=>(Base.law hp W (refl_inj hb)).weight y*f y)]
  exact sum_congr rfl fun x _=>by rw [wt]

theorem center_swap (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ := Base.law hp W hb
    let ν := Base.law hp W (refl_inj hb)
    let K := Coll.rawKer (F:=ZMod p) (matrix d)
    nrm μ (cen μ (kone' μ K))=nrm ν (cen ν (kone ν K)) := by
  intro μ ν K
  have E : μ.expect (kone' μ K)=ν.expect (kone ν K) := by
    rw [←expectation hp W hb (kone ν K)]
    exact μ.expect_congr fun x=>(row hp W hb d x).symm
  have C (x : Flat p) : cen μ (kone' μ K) x=cen ν (kone ν K) (refl p x) := by
    unfold cen
    rw [E,←row hp W hb d]
  unfold nrm ip
  apply congrArg Real.sqrt
  rw [←expectation hp W hb (fun x=>cen ν (kone ν K) x*cen ν (kone ν K) x)]
  exact μ.expect_congr fun x=>by rw [C]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
