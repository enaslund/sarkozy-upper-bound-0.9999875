module

public import Supplement.PhysicalUpperSoftNinePair
public import Supplement.PhysicalUpperLEConstruction

/-! Recover both old full marginals of the sixteen softened prime records
from the split Neumann estimates on the raw pair. Translation averaging
preserves the bound on the two potentials and preserves each marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.PartVLaws
open Sarkozy.UpperComparison
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def oldMarginal (hn : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) :=
  (graphLaw _ hn).map (fun x => half x 0)

theorem old_shift (hn : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) (c : ZMod p) (x : HalfSpace p k) :
    (oldMarginal hn).weight (LE.shift c x)=(oldMarginal hn).weight x := by
  apply map_weight_equivariant _ (fun z => half (k:=k) z 0) (LE.shift c) (LE.shift c) _ (fun _ => rfl) x
  intro z
  simpa only [LE.shift,Equiv.coe_fn_mk,one_mul] using graphLaw_weight_affine' p _ hn (α:=1) (by simp) c z

noncomputable def average (f : HalfSpace p k → ℝ) (x : HalfSpace p k) : ℝ :=
  (FiniteLaw.uniform (ZMod p)).expect fun c => f (LE.shift c x)

theorem average_shift (c : ZMod p) (f : HalfSpace p k → ℝ) (x : HalfSpace p k) :
    average f (LE.shift c x)=average f x := by
  have e (t : ZMod p) : LE.shift t (LE.shift c x)=LE.shift ((Equiv.addRight c) t) x := by
    funext v
    change x v+c+t=x v+(t+c)
    abel
  simp only [average,e]
  exact uniform_expect_equiv (Equiv.addRight c) (fun t => f (LE.shift t x))

private theorem average_rows (u : HalfSpace p k → HalfSpace p k → ℝ) (m : FiniteLaw (HalfSpace p k))
    (hu : ∀ (c : ZMod p) x z,u (LE.shift c x) (LE.shift c z)=u x z)
    (hm : ∀ (c : ZMod p) x,m.weight (LE.shift c x)=m.weight x)
    (f g : HalfSpace p k → ℝ) (hr : ∀ x,∑ z,u x z*(1+f x+g z)=m.weight x) (x : HalfSpace p k) :
    ∑ z,u x z*(1+average f x+average g z)=m.weight x := by
  let P := FiniteLaw.uniform (ZMod p)
  have eq (c : ZMod p) : (∑ z,u x z*(1+f (LE.shift c x)+g (LE.shift c z)))=m.weight x := by
    have h := hr (LE.shift c x)
    rw [←(LE.shift c).sum_comp (fun z => u (LE.shift c x) z*(1+f (LE.shift c x)+g z))] at h
    simpa only [hu,hm] using h
  have summand (z : HalfSpace p k) : u x z*(1+average f x+average g z)=
      P.expect (fun c => u x z*(1+f (LE.shift c x)+g (LE.shift c z))) := by
    rw [FiniteLaw.expect_const_mul,FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const]
    rfl
  simp_rw [summand]
  rw [←FiniteLaw.expect_sum]
  exact (P.expect_congr eq).trans (P.expect_const _)

structure CorrectedPair (ν : FiniteLaw (HalfSpace p k × HalfSpace p k)) (m : FiniteLaw (HalfSpace p k)) (C : ℝ) where
  pair : FiniteLaw (HalfSpace p k × HalfSpace p k)
  left : ∀ x,∑ z,pair.weight (x,z)=m.weight x
  right : ∀ z,∑ x,pair.weight (x,z)=m.weight z
  shift : ∀ (c : ZMod p) x z,pair.weight (LE.shift c x,LE.shift c z)=pair.weight (x,z)
  change : ∀ x z,|pair.weight (x,z)-ν.weight (x,z)| ≤ 2*C*ν.weight (x,z)

  additive : ∃ f g : HalfSpace p k → ℝ,(∀ x,|f x| ≤ C) ∧ (∀ y,|g y| ≤ C) ∧
    ∀ x y,pair.weight (x,y)=ν.weight (x,y)*(1+f x+g y)

variable (w : Target.Weil) (hp : 2^47≤p)
  (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
  (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) (φ : Pat (st k))

/-- Both complete marginals and the pointwise size of the repair on the actual raw prime pair. -/
theorem corrected_exists (D : LE.InvariantEstimates (rawPair hn φ w hp) (oldMarginal hn₂)) :
    Nonempty (CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂)
      (denseFN D.N D.U D.K D.ρ (LE.residualCap (rawPair hn φ w hp) (oldMarginal hn₂) D.ρ))) := by
  let ν := rawPair hn φ w hp
  let m := oldMarginal hn₂
  let C := denseFN D.N D.U D.K D.ρ (LE.residualCap ν m D.ρ)
  obtain ⟨f,g,hf,hg,row,col⟩ := D.toNeumann.exists_repair
  have hf' (x) : |average f x|≤C := (FiniteLaw.uniform (ZMod p)).abs_expect_le_const fun _ => hf _
  have hg' (z) : |average g z|≤C := (FiniteLaw.uniform (ZMod p)).abs_expect_le_const fun _ => hg _
  let weight := fun x z => ν.weight (x,z)*(1+average f x+average g z)
  have left (x) : (∑ z,weight x z)=m.weight x :=
    average_rows _ m (raw_shift hn φ w hp) (old_shift hn₂) f g row x
  have right (z) : (∑ x,weight x z)=m.weight z := by
    have h := average_rows (fun z x => ν.weight (x,z)) m (fun c z x => raw_shift hn φ w hp c x z)
      (old_shift hn₂) g f (fun z => by simpa only [add_right_comm (1:ℝ)] using col z) z
    simpa only [weight,add_right_comm (1:ℝ) (average g z)] using h
  let pair : FiniteLaw (HalfSpace p k × HalfSpace p k) := {
    weight := fun z => weight z.1 z.2
    nonneg := fun z => mul_nonneg (ν.nonneg z) (by
      have gate : 2*C<1 := D.gate
      linarith [(abs_le.mp (hf' z.1)).1,(abs_le.mp (hg' z.2)).1])
    total := by rw [Fintype.sum_prod_type]; simpa only [left] using m.total }
  refine ⟨⟨pair,left,right,?_,?_,⟨average f,average g,hf',hg',fun _ _ => rfl⟩⟩⟩
  · intro c x z
    change ν.weight (LE.shift c x,LE.shift c z)*(1+average f (LE.shift c x)+average g (LE.shift c z))=_
    rw [average_shift,average_shift]
    exact congrArg (·*(1+average f x+average g z)) (raw_shift hn φ w hp c x z)
  · intro x z
    change |ν.weight (x,z)*(1+average f x+average g z)-ν.weight (x,z)|≤_
    rw [show ν.weight (x,z)*(1+average f x+average g z)-ν.weight (x,z)=
      (average f x+average g z)*ν.weight (x,z) by ring,abs_mul,abs_of_nonneg (ν.nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (ν.nonneg _)
    linarith [abs_add_le (average f x) (average g z),hf' x,hg' z]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft
