module

public import Supplement.SelectedMiddleL20Chart
public import Sarkozy.PositiveRoots.GraphMarginal

/-! A pointwise upper bound for any two distinct slots in an injective
graph law. The sum of the two exchanged pair masses is square-affine
invariant and symmetric, hence constant off the diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected
open Finset Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.PositiveRoots
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem graph_pair_bound (hm : quadraticChar F (-1)= -1) (G : OrientedGraph U)
    (hn : (injLabellings F G).Nonempty) {i j : U} (hij : i≠j) (a b : F) :
    pairMass G hn i j (a,b)≤ 2/((Fintype.card F:ℝ)*(Fintype.card F-1)) := by
  have hp : (1:ℝ)<Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hden : 0<(Fintype.card F:ℝ)*(Fintype.card F-1) := mul_pos (by linarith) (by linarith)
  by_cases h : a=b
  · rw [pairMass_diag G hn hij h]; positivity
  let M (x y : F) := pairMass G hn i j (x,y)
  have pos (x y) : 0≤ M x y := FiniteLaw.expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
  have aff (α β : F) (hα : quadraticChar F α=1) (x y : F) :
      M (α*x+β) (α*y+β)+M (α*y+β) (α*x+β)=M x y+M y x :=
    congrArg₂ (·+·) (pairMass_affine G hn i j hα β (x,y)) (pairMass_affine G hn i j hα β (y,x))
  have pair (x y : F) (hx : x≠y) : M x y+M y x=M a b+M b a :=
    pair_const hm (m:=fun s t => M s t+M t s) aff (fun s t => add_comm _ _) hx h
  have total : ∑ x, ∑ y,M x y=1 := by
    let μ := graphLaw G hn
    change (∑ x,∑ y,μ.expect (fun f => if (f i,f j)=(x,y) then 1 else 0))=_
    have eval (f : U→F) : ∑ x,∑ y, (if (f i,f j)=(x,y) then (1:ℝ) else 0)=1 := by
      rw [←Fintype.sum_prod_type']
      simp
    calc _ = μ.expect (fun f => ∑ x,∑ y,(if (f i,f j)=(x,y) then (1:ℝ) else 0)) := by simp_rw [FiniteLaw.expect_sum]
         _ = _ := by simp_rw [eval,FiniteLaw.expect_const]
  have hs := sum_offdiag_const (F:=F) (M a b+M b a)
  have he (s t : F) : M s t+M t s=if s=t then 0 else M a b+M b a := by
    split_ifs with he
    · subst t; dsimp only [M]; rw [pairMass_diag G hn hij rfl,zero_add]
    · exact pair s t he
  have H : (Fintype.card F:ℝ)*(Fintype.card F-1)*(M a b+M b a)=2 := by
    rw [←hs]
    simp_rw [←he,sum_add_distrib]
    rw [sum_comm (f:=fun x y => M y x),total]
    norm_num
  change M a b≤ _
  rw [le_div_iff₀ hden]
  nlinarith only [H,mul_nonneg hden.le (pos b a)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected
