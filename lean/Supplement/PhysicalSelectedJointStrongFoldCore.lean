module

public import Supplement.PhysicalSelectedJointUniformRoot
public import Sarkozy.Interpolation.StrongFInputs

/-! Field-coordinate chart for the actual two-layer fold in the weighted
restoration estimate of Section 31. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold

open Finset Function Sarkozy.L20Cap Sarkozy.DensityUpgrade Sarkozy.PartV

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The four outer labels are followed by the two middle labels. -/
def pack (z : CoreT F × PairT F) : Fin (4+2) → F := Fin.append z.1.val ![z.2.val.1,z.2.val.2]

variable [Nonempty (CoreT F)] [Nonempty (PairT F)]

noncomputable def core (F : Type) [Field F] [Fintype F] [DecidableEq F] [Nonempty (CoreT F)] :=
  (coreLaw (F:=F)).map Subtype.val

noncomputable def base (F : Type) [Field F] [Fintype F] [DecidableEq F] [Nonempty (CoreT F)] [Nonempty (PairT F)] :=
  (coreLaw (F:=F)).product (pairLaw (F:=F))

noncomputable def law (h6 : 6 ≤ Fintype.card F) := (L20Cap.halfLaw h6).map pack

omit [Field F] [Fintype F] [DecidableEq F] [Nonempty (CoreT F)] [Nonempty (PairT F)] in
private theorem two (y : Fin 2 → F) : ![y 0,y 1]=y := by funext k; fin_cases k <;> rfl

omit [Nonempty (PairT F)] in
theorem core_pair (hm : quadraticChar F (-1) = -1) (a b : Fin 4) (hn : a≠b)
    (hs : ∀ u v : F,wPair a b v u=wPair a b u v) (h : (Fin 2 → F) → ℝ) :
    ∑ x,(core F).weight x*h ![x a,x b]=∑ y,distinctPair F y*h y := by
  change ((coreLaw (F:=F)).map Subtype.val).expect _ = _
  rw [FiniteLaw.expect_map]
  change coreLaw.expect (fun c : CoreT F => h ![c.val a,c.val b]) = _
  rw [expect_pair a b (fun u v => h ![u,v])]
  have H := sum_distinctPair (fun u v : F => h ![u,v])
  simp only [two] at H
  rw [H,mul_sum]
  apply sum_congr rfl; intro u _
  rw [mul_sum]
  apply sum_congr rfl; intro v _
  by_cases he : u=v
  · subst v; simp [wPair_diag a b hn]
  · simp [he,wPair_unif hm hn hs he,one_div]

omit [Nonempty (CoreT F)] in
theorem pair_weight (x : Fin 2 → F) :
    ((pairLaw (F:=F)).map (fun b => ![b.val.1,b.val.2])).weight x=distinctPair F x := by
  classical
  let e (b : PairT F) : Fin 2 → F := ![b.val.1,b.val.2]
  have hinj : Injective e := by
    intro a b h
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  change (∑ b,if e b=x then (pairLaw (F:=F)).weight b else 0)=_
  by_cases h : x 0=x 1
  · rw [distinctPair,ite_eq_left h]
    apply sum_eq_zero; intro b _
    apply ite_eq_right; intro he
    exact b.property ((congrFun he 0).trans (h.trans (congrFun he 1).symm))
  · let b : PairT F := ⟨(x 0,x 1),h⟩
    have hb : e b=x := two x
    conv_lhs => rw [←hb]
    simp only [hinj.eq_iff,sum_ite_eq',mem_univ,ite_true]
    change ((Fintype.card (PairT F):ℝ)⁻¹)=distinctPair F x
    rw [card_pairT,distinctPair,ite_eq_right h]

omit [Field F] [Fintype F] [DecidableEq F] [Nonempty (CoreT F)] [Nonempty (PairT F)] in
private theorem append_iff {m n : ℕ} (u : Fin m → F) (v : Fin n → F) (x : Fin (m+n) → F) :
    Fin.append u v=x ↔ u=(fun k => x (Fin.castAdd n k)) ∧ v=(fun k => x (Fin.natAdd m k)) := by
  constructor
  · rintro rfl
    exact ⟨funext (fun k => (Fin.append_left _ _ k).symm),funext (fun k => (Fin.append_right _ _ k).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact (Fin.appendEquiv m n).apply_symm_apply x

private theorem ind (P Q T : Prop) [Decidable P] [Decidable Q] [Decidable T] (h : T ↔ P ∧ Q) :
    (if T then (1:ℝ) else 0) = (if P then 1 else 0)*(if Q then 1 else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

/-- The unconditioned physical chart has the exact product of its core
and uniform distinct-pair weights. -/
theorem base_weight (x : Fin (4+2) → F) : ((base F).map pack).weight x =
    (core F).weight (fun k => x (Fin.castAdd 2 k)) * distinctPair F (fun k => x (Fin.natAdd 4 k)) := by
  rw [←pair_weight,weight_eq_expect,FiniteLaw.expect_map]
  let f (c : CoreT F) : ℝ := if c.val=(fun k => x (Fin.castAdd 2 k)) then 1 else 0
  let g (b : PairT F) : ℝ := if ![b.val.1,b.val.2]=(fun k => x (Fin.natAdd 4 k)) then 1 else 0
  calc _ = (base F).expect (fun z => f z.1*g z.2) := by
         apply FiniteLaw.expect_congr; intro z
         dsimp only [f,g,Function.comp_apply,pack]
         exact ind _ _ _ (append_iff _ _ _)
       _ = (coreLaw (F:=F)).expect f * (pairLaw (F:=F)).expect g := FiniteLaw.expect_product_mul ..
       _ = _ := by rw [weight_eq_expect,weight_eq_expect,core,FiniteLaw.expect_map,FiniteLaw.expect_map]; rfl

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold
