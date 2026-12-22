module

public import Supplement.SelectedUpperRowSampling
public import Sarkozy.PartVLaws.GraphRowRead
public import Sarkozy.BlockRows.UpperJoint

/-! Correlation and covariance of the two outer rows of an edgeless matching
graph after the middle row is pinned. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Sampling

open Finset Sarkozy.PartV Sarkozy.TailCorr Sarkozy.Peyre Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.FiveType
  Sarkozy.FiveType.Blocks

variable {Q F : Type} [Fintype Q] [DecidableEq Q] [Fintype F] [DecidableEq F]

def pack : ((Q → F) × (Q → F)) ≃ (Fin 2 × Q → F) where
  toFun z t := ![z.1,z.2] t.1 t.2
  invFun ω := (fun q => ω (0,q),fun q => ω (1,q))
  left_inv _ := rfl
  right_inv _ := by funext ⟨i,q⟩; fin_cases i <;> rfl

omit [DecidableEq Q] [Fintype F] in
private theorem good_iff (x b y : Q → F) (hb : Function.Injective b) :
    JInj ![x,b,y] ↔ Good (univ.image b) (pack (x,y)) := by
  constructor
  · intro h
    have hx := (inj2_iff x b).mp ((inj3_iff x b y).mp h).1
    have hy := (inj2_iff y b).mp (inj2_of_inj3 h)
    have hxy (u v : Q) : x u ≠ y v := fun hh =>
      (by decide : (0:Fin 3) ≠ 2) (Prod.mk.inj (h (a₁:=(0,u)) (a₂:=(2,v)) hh)).1
    constructor
    · intro ⟨a,u⟩ ⟨d,v⟩ he
      fin_cases a <;> fin_cases d
      · exact Prod.ext rfl (hx.2.1 he)
      · exact (hxy _ _ he).elim
      · exact (hxy _ _ he.symm).elim
      · exact Prod.ext rfl (hy.2.1 he)
    · rintro ⟨a,q⟩
      fin_cases a
      · exact hx.2.2 q
      · exact hy.2.2 q
  · rintro ⟨h,hout⟩
    have hx (q u : Q) : x q ≠ b u := fun he =>
      hout (0,q) (mem_image.mpr ⟨u,mem_univ _,he.symm⟩)
    have hy (q u : Q) : y q ≠ b u := fun he =>
      hout (1,q) (mem_image.mpr ⟨u,mem_univ _,he.symm⟩)
    have hxy (q u : Q) : x q ≠ y u := fun he =>
      (by decide : (0:Fin 2) ≠ 1) (Prod.mk.inj (h (a₁:=(0,q)) (a₂:=(1,u)) he)).1
    intro ⟨a,q⟩ ⟨d,u⟩ he
    fin_cases a <;> fin_cases d
    · exact Prod.ext rfl (Prod.mk.inj (h (a₁:=(0,q)) (a₂:=(0,u)) he)).2
    · exact (hx _ _ he).elim
    · exact (hxy _ _ he).elim
    · exact (hx _ _ he.symm).elim
    · exact Prod.ext rfl (hb he)
    · exact (hy _ _ he.symm).elim
    · exact (hxy _ _ he.symm).elim
    · exact (hy _ _ he).elim
    · exact Prod.ext rfl (Prod.mk.inj (h (a₁:=(1,q)) (a₂:=(1,u)) he)).2

private def side (Q : Type) [Fintype Q] (i : Fin 2) : Finset (Fin 2 × Q) :=
  univ.filter (fun v => v.1 = i)

private def sideEquiv (i : Fin 2) : Q ≃ side Q i where
  toFun q := ⟨(i,q), by simp [side]⟩
  invFun v := v.1.2
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext ((mem_filter.mp v.2).2.symm) rfl

omit [DecidableEq Q] [Fintype F] [DecidableEq F] in
private theorem side_read (i : Fin 2) (ω ω' : Fin 2 × Q → F) :
    (fun q => ω (i,q)) = (fun q => ω' (i,q)) ↔
      (fun v : side Q i => ω v) = (fun v : side Q i => ω' v) := by
  constructor
  · intro h
    funext v
    obtain ⟨q,rfl⟩ := (sideEquiv i).surjective v
    exact congrFun h q
  · intro h
    funext q
    exact congrFun h (sideEquiv i q)

/-- The complete matching covariance, conditional on any supported middle
row. The numerator is the number of coordinates in an outer row. -/
theorem matching_form (E : FiniteLaw (Fin 3 → Q → F)) {c : ℝ}
    (hE : ∀ ω, E.weight ω = if JInj ω then c else 0)
    (hk : Fintype.card Q ≤ 6) (hp : 21 ≤ Fintype.card F) (b : Q → F) (hb : (nuOf E).weight b ≠ 0) :
    FormBound (nubOf E b) (matchCov (kernelOf E E b))
      ((Fintype.card Q:ℝ)/((Fintype.card F:ℝ)-20)) := by
  classical
  let μ := BlockRows.condLaw E b
  let ν := μ.map (pack (Q:=Q) (F:=F))
  have hbi := inj_of_nu E hE hb
  have hw (ω : Fin 2 × Q → F) : ν.weight ω =
      if Good (univ.image b) ω then c/(nuOf E).weight b else 0 := by
    rw [show ν = μ.map pack from rfl,map_equiv_weight]
    rw [show μ = BlockRows.condLaw E b from rfl,BlockRows.condLaw_weight E hb,hE]
    have h := good_iff (pack.symm ω).1 b (pack.symm ω).2 hbi
    have eqp : pack ((pack.symm ω).1,(pack.symm ω).2) = ω := pack.apply_symm_apply _
    rw [eqp] at h
    rw [if_congr h rfl rfl]
    split_ifs <;> simp
  have hsize : (univ.image b).card + Fintype.card (Fin 2 × Q) + 1 ≤ 20 := by
    rw [card_image_of_injective _ hbi,card_univ,Fintype.card_prod,Fintype.card_fin]
    omega
  have cardSide (i : Fin 2) : (side Q i).card = Fintype.card Q := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (sideEquiv i).symm
  have hs : Disjoint (side Q 0) (side Q 1) := by
    apply disjoint_left.mpr
    intro v h₀ h₁
    exact (by decide : (0:Fin 2) ≠ 1) (((mem_filter.mp h₀).2.symm).trans (mem_filter.mp h₁).2)
  have h := disjoint_rows ν (univ.image b) hw hsize hp _ _ hs ((cardSide 0).trans (cardSide 1).symm)
  rw [cardSide] at h
  have hρ : maxCorr μ Prod.fst Prod.snd ≤ (Fintype.card Q:ℝ)/((Fintype.card F:ℝ)-20) := by
    have eqr := Cuts.maxCorr_eq_of_pairLaw μ ν Prod.fst Prod.snd (fun ω q => ω (0,q))
      (fun ω q => ω (1,q)) (fun f => (FiniteLaw.expect_map μ pack
        (fun z => f (fun q => z (0,q)) (fun q => z (1,q)))).symm)
    rw [eqr,maxCorr_congr ν (side_read 0) (side_read 1)]
    exact h
  have hsym (σ : Equiv.Perm (Fin 3)) (ω : Fin 3 → Q → F) : E.weight (ω ∘ σ) = E.weight ω := by
    rw [hE,hE]
    apply if_congr _ rfl rfl
    change Function.Injective ((fun t : Fin 3 × Q => ω t.1 t.2) ∘ (σ.prodCongr (Equiv.refl Q))) ↔ _
    rw [EquivLike.injective_comp]
    rfl
  have hn : (20:ℝ)<Fintype.card F := by exact_mod_cast hp
  intro f g
  unfold matchCov
  rw [kf_sub_one,kf_kernelOf_eq E E (gamSupported_self E (hsym (Equiv.swap 0 2))) hb rfl]
  exact exact_rows _ _ (condLaw_exact E hsym hb) hρ (div_nonneg (Nat.cast_nonneg _) (by linarith)) f g

end Sarkozy.RecordInduction.UpperPrime.Sampling
