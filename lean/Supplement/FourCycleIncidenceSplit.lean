module

public import Supplement.FourCycleIncidenceEval

/-! Restriction from all homogeneous binary quadratics to quadratic forms
splitting in two distinct projective roots. Each unordered pair has p−1
nonzero scalar multiples and contributes two ordered columns. -/
@[expose] public section
namespace Sarkozy.DLK.Incidence
open Finset Sarkozy.Target

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]

private abbrev Pairs (p : ℕ) [Fact p.Prime] := ↥(distinctPairs p)
private theorem apart (z : Pairs p) : z.val.1 ≠ z.val.2 := (mem_filter.mp z.property).2

private noncomputable def orient (z : Pairs p) : Bool :=
  decide ((Fintype.equivFin (Point p)) z.val.1 < (Fintype.equivFin (Point p)) z.val.2)

private def scaledPair (u : (ZMod p)ˣ) (z : Pairs p) : Quad p :=
  (u : ZMod p) • factors z.val.1 z.val.2

private theorem roots (u : (ZMod p)ˣ) (z : Pairs p) (a : Point p) :
    value (scaledPair u z) a=0 ↔ a=z.val.1 ∨ a=z.val.2 := by
  have zdet (b : Point p) : det b a=0 ↔ a=b := by
    constructor
    · intro h;by_contra hn;exact det_ne (Ne.symm hn) h
    · rintro rfl;exact det_self _
  simp only [scaledPair,value_smul,value_factors,mul_eq_zero,Units.ne_zero,false_or,zdet]

private theorem scale_inj (z : Pairs p) {s t : (ZMod p)ˣ} (e : scaledPair s z=scaledPair t z) : s=t := by
  apply Units.ext
  obtain ⟨⟨a,b⟩,hm⟩ := z
  cases a with
  | none =>
    cases b with
    | none => simpa [scaledPair,factors,projRep] using congrArg (fun q : Quad p=>q.2.2) e
    | some b => simpa [scaledPair,factors,projRep] using congrArg (fun q : Quad p=>q.2.1) e
  | some a =>
    cases b with
    | none => simpa [scaledPair,factors,projRep] using congrArg (fun q : Quad p=>q.2.1) e
    | some b => simpa [scaledPair,factors,projRep] using congrArg (fun q : Quad p=>q.1) e

private noncomputable def splitIndex (u : (ZMod p)ˣ × Pairs p) : Quad p × Bool :=
  (scaledPair u.1 u.2,orient u.2)

private theorem splitIndex_injective : Function.Injective (splitIndex (p:=p)) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ eq
  have e : scaledPair s x=scaledPair t y := congrArg Prod.fst eq
  have flag : orient x=orient y := congrArg Prod.snd eq
  have h (a : Point p) : (a=x.val.1 ∨ a=x.val.2) ↔ (a=y.val.1 ∨ a=y.val.2) := by
    rw [←roots s x,←roots t y,e]
  have ha := (h x.val.1).mp (Or.inl rfl)
  have hb := (h x.val.2).mp (Or.inr rfl)
  have xy : x=y := by
    apply Subtype.ext
    rcases ha with H|H <;> rcases hb with K|K
    · exact (apart x (H.trans K.symm)).elim
    · exact Prod.ext H K
    · let k := Fintype.equivFin (Point p)
      change decide (k x.val.1<k x.val.2)=decide (k y.val.1<k y.val.2) at flag
      rw [H,K] at flag
      have ne := k.injective.ne (apart y)
      rcases lt_or_gt_of_ne ne with lt|gt
      · simp [lt,not_lt_of_ge lt.le] at flag
      · simp [gt,not_lt_of_ge gt.le] at flag
    · exact (apart x (H.trans K.symm)).elim
  subst y
  exact Prod.ext (scale_inj x e) rfl

private theorem scaled_column (u : (ZMod p)ˣ) (x z : Pairs p) :
    quadraticChar (ZMod p) (value (scaledPair u z) x.val.1*value (scaledPair u z) x.val.2) =
      fourCycleMatrix p x.val z.val := by
  have eq : value (scaledPair u z) x.val.1*value (scaledPair u z) x.val.2 =
      (u:ZMod p)^2*(det z.val.1 x.val.1*det z.val.1 x.val.2*(det z.val.2 x.val.1*det z.val.2 x.val.2)) := by
    simp only [scaledPair,value_smul,value_factors];ring
  rw [eq,map_mul,quadraticChar_sq_one' u.ne_zero,one_mul]
  rfl

set_option maxHeartbeats 1000000 in
theorem split_columns (v : ↥(distinctPairs p)→ℝ) :
    (∑ z : ↥(distinctPairs p), (∑ x : ↥(distinctPairs p), v x * (fourCycleMatrix p x.val z.val:ℝ))^2) ≤
      (2/((p:ℝ)-1)) * ∑ q : Quad p, (∑ x : ↥(distinctPairs p), v x *
        ((quadraticChar (ZMod p) (value q x.val.1 * value q x.val.2):ℤ):ℝ))^2 := by
  classical
  let F := fun q : Quad p => (∑ x : Pairs p,v x*((quadraticChar (ZMod p) (value q x.val.1 * value q x.val.2):ℤ):ℝ))^2
  let c := fun z : Pairs p => (∑ x : Pairs p,v x*(fourCycleMatrix p x.val z.val : ℝ))^2
  have ev (u : (ZMod p)ˣ) (z : Pairs p) : F (scaledPair u z)=c z := by
    simp only [F,c,scaled_column]
  have ca : (Fintype.card (ZMod p)ˣ:ℝ)=(p:ℝ)-1 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime),Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
    norm_num
  have cp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have bound : ((p:ℝ)-1)*(∑ z,c z)≤2*(∑ q,F q) := by
    calc _ = ∑ w : (ZMod p)ˣ × Pairs p, F (splitIndex w).1 := by
            rw [Fintype.sum_prod_type]
            simp only [splitIndex,ev,sum_const,card_univ,nsmul_eq_mul,ca]
         _ = ∑ m ∈ univ.image (splitIndex (p:=p)),F m.1 :=
           by rw [sum_image (fun _ _ _ _ h=>splitIndex_injective h)]
         _ ≤ ∑ m : Quad p×Bool,F m.1 :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sq_nonneg _)
         _ = _ := by rw [Fintype.sum_prod_type];simp [two_mul,sum_add_distrib]
  change (∑ z,c z)≤2/((p:ℝ)-1)*(∑ q,F q)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [cp])]
  simpa only [mul_comm (∑ z,c z)] using bound

end Sarkozy.DLK.Incidence
