module

public import Supplement.FourCycleAction
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Ordered distinct pairs as the projective group modulo its split torus

The base pair is `(0,∞)`. Matrices with two prescribed columns move that
pair to any ordered pair of distinct lines. The stabilizing matrices are
diagonal in the paper's coordinates, and their projective action records
the ratio of their diagonal entries.
-/

@[expose] public section

open Finset

namespace Sarkozy.DLK

open Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private theorem wedge_rep_ne {a b : Option (ZMod p)} (hab : a ≠ b) :
    wedge (projRep p a) (projRep p b) ≠ 0 := by
  cases a <;> cases b <;> simp_all [wedge, projRep, sub_eq_zero]

/-- The automorphism with columns `u,v`, written in the coordinates of `projRep`. -/
def columnFrame (u v : ZMod p × ZMod p) (h : wedge u v ≠ 0) : PlaneAut p where
  toFun x := x.1 • u + x.2 • v
  invFun y := (wedge y v / wedge u v, wedge u y / wedge u v)
  map_add' x y := by ext <;> simp [smul_eq_mul] <;> ring
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring
  left_inv x := by
    ext <;> dsimp [wedge, smul_eq_mul] <;> apply (div_eq_iff h).mpr <;> unfold wedge <;> ring
  right_inv y := by
    ext <;> dsimp [smul_eq_mul] <;> field_simp [h] <;> unfold wedge <;> ring

/-- The base point of the homogeneous space in §15. -/
def basePair (p : ℕ) [Fact p.Prime] : distinctPairs p :=
  ⟨(some 0, none), by simp [distinctPairs]⟩

/-- The ordered-pair action gives the usual left group action on the homogeneous space. -/
instance projectiveActionOnPairs (p : ℕ) [Fact p.Prime] :
    MulAction (ProjectiveGroup p) (distinctPairs p) :=
  MulAction.compHom _ (projectivePairAction p)

theorem projectivePairAction_transitive (x : distinctPairs p) :
    ∃ g : ProjectiveGroup p, g • basePair p = x := by
  obtain ⟨⟨a,b⟩,hab⟩ := x
  have hne : b ≠ a := (mem_filter.mp hab).2.symm
  let g := columnFrame (projRep p b) (projRep p a) (wedge_rep_ne hne)
  refine ⟨⟨projectiveLinearAction p g, g, rfl⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change linePoint (g (0,1)) = a
    simpa only [g, columnFrame, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      zero_smul, one_smul, zero_add] using linePoint_projRep a
  · change linePoint (g (1,0)) = b
    simpa only [g, columnFrame, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      zero_smul, one_smul, add_zero] using linePoint_projRep b

/-- Lift a diagonal homothety to the projective group. -/
def splitDilation (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ProjectiveGroup p where
  toFun a := ⟨projectiveDilation a, by
    let g := columnFrame ((a : ZMod p), 0) (0, 1) (by simp [wedge])
    refine ⟨g, Equiv.ext fun t => ?_⟩
    cases t <;> simp [projectiveLinearAction, linearPoint, g, columnFrame, linePoint,
      projRep, projectiveDilation, smul_eq_mul, mul_comm]⟩
  map_one' := Subtype.ext (Equiv.ext fun t => by cases t <;> simp [projectiveDilation])
  map_mul' a b := Subtype.ext (Equiv.ext fun t => by cases t <;>
    simp [projectiveDilation, mul_assoc])

theorem splitDilation_injective : Function.Injective (splitDilation p) := by
  intro a b hab
  have he := congrArg (fun g : ProjectiveGroup p => g.val (some 1)) hab
  change some ((a : ZMod p) * 1) = some ((b : ZMod p) * 1) at he
  exact Units.ext (by simpa using he)

theorem projectiveRep_image (A : PlaneAut p) (t : Option (ZMod p)) :
    ∃ s : (ZMod p)ˣ, A (projRep p t) = (s : ZMod p) • projRep p (projectiveLinearAction p A t) := by
  obtain ⟨u, hu⟩ := projRep_linePoint (A (projRep p t)) (A.map_ne_zero_iff.mpr (projRep_ne_zero t))
  refine ⟨u⁻¹, ?_⟩
  change _ = (_ : ZMod p) • projRep p (linePoint _)
  rw [hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

private theorem plane_expand (A : PlaneAut p) (v : ZMod p × ZMod p) :
    A v = v.1 • A (1,0) + v.2 • A (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [smul_eq_mul]

theorem stabilizer_basePair_eq :
    MulAction.stabilizer (ProjectiveGroup p) (basePair p) = (splitDilation p).range := by
  ext g
  constructor
  · intro h
    obtain ⟨A,hA⟩ := g.property
    have hg : projectivePairPerm g.val (basePair p) = basePair p := h
    have h₀ : projectiveLinearAction p A (some 0) = some 0 := by
      rw [hA]; exact congrArg (fun x : distinctPairs p => x.val.1) hg
    have hinfty : projectiveLinearAction p A none = none := by
      rw [hA]; exact congrArg (fun x : distinctPairs p => x.val.2) hg
    obtain ⟨u, hu⟩ := projectiveRep_image A none
    obtain ⟨v, hv⟩ := projectiveRep_image A (some 0)
    rw [hinfty] at hu
    rw [h₀] at hv
    refine ⟨u / v, Subtype.ext (Equiv.ext fun t => ?_)⟩
    rw [← hA]
    change projectiveDilation (u / v) t = linePoint (A (projRep p t))
    rw [plane_expand]
    change A (1,0) = (u : ZMod p) • (1,0) at hu
    change A (0,1) = (v : ZMod p) • (0,1) at hv
    rw [hu, hv]
    cases t with
    | none => simp [projectiveDilation, projRep, linePoint, smul_eq_mul]
    | some t =>
      change some ((↑(u / v) : ZMod p) * t) =
        linePoint (t • ((u : ZMod p) • (1, 0)) + (1 : ZMod p) • ((v : ZMod p) • (0, 1)))
      simp only [Units.val_div_eq_div_val, one_smul, linePoint, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
        v.ne_zero, ↓reduceIte, Option.some.injEq]
      ring
  · rintro ⟨u, rfl⟩
    change projectivePairPerm (projectiveDilation u) (basePair p) = basePair p
    apply Subtype.ext
    simp [projectivePairPerm, projectiveDilation, basePair]

/-- The points of the ordered-pair representation are equivariantly the cosets
of the base-pair stabilizer, explicitly identified above with the split torus. -/
noncomputable def pairCosetEquiv (p : ℕ) [Fact p.Prime] :
    (ProjectiveGroup p ⧸ MulAction.stabilizer (ProjectiveGroup p) (basePair p)) ≃ distinctPairs p :=
  Equiv.ofBijective _ ⟨MulAction.injective_ofQuotientStabilizer _ _, fun x => by
    obtain ⟨g, hg⟩ := projectivePairAction_transitive x
    exact ⟨QuotientGroup.mk g, hg⟩⟩

theorem pairCosetEquiv_smul (g : ProjectiveGroup p)
    (q : ProjectiveGroup p ⧸ MulAction.stabilizer (ProjectiveGroup p) (basePair p)) :
    pairCosetEquiv p (g • q) = g • pairCosetEquiv p q :=
  MulAction.ofQuotientStabilizer_smul _ _ g q

theorem stabilizer_basePair_card :
    Nat.card (MulAction.stabilizer (ProjectiveGroup p) (basePair p)) = p - 1 := by
  rw [stabilizer_basePair_eq, ← Nat.card_congr (MonoidHom.ofInjective splitDilation_injective).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units]

theorem distinctPairs_card : Nat.card (distinctPairs p) = (p + 1) * p := by
  have he : distinctPairs p = (univ : Finset (Option (ZMod p))).offDiag := by
    ext x
    simp [distinctPairs, mem_offDiag]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, he, offDiag_card, card_univ, Fintype.card_option, ZMod.card]
  rw [Nat.mul_succ]
  omega

/-- The order obtained from the transitive action and the diagonal stabilizer. -/
theorem projectiveGroup_card : Nat.card (ProjectiveGroup p) = (p+1) * p * (p-1) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer _ (basePair p)),
    Nat.card_congr (pairCosetEquiv p), distinctPairs_card, stabilizer_basePair_card]

/-- The kernel on the plane automorphisms consists exactly of nonzero scalar maps. -/
theorem projectiveLinearAction_eq_one_iff (A : PlaneAut p) :
    projectiveLinearAction p A = 1 ↔ ∃ c : (ZMod p)ˣ, ∀ v, A v = (c : ZMod p) • v := by
  constructor
  · intro h
    have rep (x : Option (ZMod p)) :
        ∃ c : (ZMod p)ˣ, A (projRep p x) = (c : ZMod p) • projRep p x := by
      simpa only [h, Equiv.Perm.one_apply] using projectiveRep_image A x
    obtain ⟨u,hu⟩ := rep none
    obtain ⟨v,hv⟩ := rep (some 0)
    obtain ⟨w,hw⟩ := rep (some 1)
    change A (1,0) = (u : ZMod p) • (1,0) at hu
    change A (0,1) = (v : ZMod p) • (0,1) at hv
    change A (1,1) = (w : ZMod p) • (1,1) at hw
    rw [plane_expand, hu, hv] at hw
    have huv : u = v := by
      have hx := congrArg Prod.fst hw
      have hy := congrArg Prod.snd hw
      simp [smul_eq_mul] at hx hy
      exact Units.ext (hx.trans hy.symm)
    subst v
    refine ⟨u, fun x => ?_⟩
    rw [plane_expand, hu, hv]
    ext <;> simp [smul_eq_mul, mul_comm]
  · rintro ⟨c,hc⟩
    apply Equiv.ext
    intro x
    change linePoint (A (projRep p x)) = x
    rw [hc, linePoint_smul _ c.ne_zero, linePoint_projRep]

/-- The permutation used for the unipotent trace belongs to the projective group. -/
theorem projectiveTranslation_mem : projectiveTranslation (p := p) ∈ ProjectiveGroup p := by
  let A := columnFrame (1,0) (1,1) (by simp [wedge] : wedge (p := p) (1,0) (1,1) ≠ 0)
  refine ⟨A, Equiv.ext fun x => ?_⟩
  cases x <;> simp [projectiveLinearAction, A, columnFrame, linearPoint, linePoint,
    projRep, projectiveTranslation, smul_eq_mul]

end Sarkozy.DLK
