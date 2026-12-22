module

public import Supplement.PhysicalUpperLineMatchingContraction

/-! A translation-invariant coupling on the observed CL labels with the
two exact original marginals and the support of the six strict edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) G).Nonempty) (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
local notation "μ" => marginal hn
local notation "ν" => rawPair hn hp h3 w
local notation "σ" => TranslationRepair.shift (p:=p)

theorem marginal_shift (c : ZMod p) (x : Y p) : (μ).weight (σ c x)=(μ).weight x := by
  exact map_weight_equivariant (graphLaw G hn) read (TranslationRepair.shift c) (σ c)
    (graphLaw_weight_translate G hn c) (fun _=>rfl) x

theorem raw_shift (c : ZMod p) (x y : Y p) : (ν).weight (σ c x,σ c y)=(ν).weight (x,y) := by
  change (μ).weight (σ c x)*((μ).weight (σ c y)*matchK (σ c x) (σ c y))/mass hn=_
  rw [marginal_shift,marginal_shift]
  have eq (j) : (σ c y) (rot j)-(σ c x) j=y (rot j)-x j := add_sub_add_right_eq_sub .. 
  simp only [rawPair,matchK,eq]

noncomputable def average (f : Y p→ℝ) (x : Y p) := (u1 p).expect fun c=>f (σ c x)

theorem average_shift (c : ZMod p) (f : Y p→ℝ) (x : Y p) : average f (σ c x)=average f x := by
  have eq (t : ZMod p) : σ t (σ c x)=σ ((Equiv.addRight c) t) x := by
    funext j
    change x j+c+t=x j+(t+c)
    abel
  simp only [average,eq]
  exact uniform_expect_equiv (Equiv.addRight c) (fun t=>f (σ t x))

private theorem average_rows (u : Y p→Y p→ℝ) (inv : ∀ (c : ZMod p) x y,u (σ c x) (σ c y)=u x y)
    (a b : Y p→ℝ) (row : ∀x,∑ y,u x y*(1+a x+b y)=(μ).weight x) (x : Y p) :
    ∑ y,u x y*(1+average a x+average b y)=(μ).weight x := by
  have eq (c : ZMod p) : ∑ y,u x y*(1+a (σ c x)+b (σ c y))=(μ).weight x := by
    have h := row (σ c x)
    rw [←Equiv.sum_comp (σ c) (fun y=>u (σ c x) y*(1+a (σ c x)+b y))] at h
    simpa only [inv,marginal_shift hn c x] using h
  have term (y) : u x y*(1+average a x+average b y)=
      (u1 p).expect (fun c=>u x y*(1+a (σ c x)+b (σ c y))) := by
    rw [FiniteLaw.expect_const_mul,FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const];rfl
  simp_rw [term]
  rw [←FiniteLaw.expect_sum]
  exact ((u1 p).expect_congr eq).trans ((u1 p).expect_const _)

structure Correction where
  a : Y p→ℝ
  b : Y p→ℝ
  small_a : ∀x,|a x|≤943/1000000
  small_b : ∀x,|b x|≤943/1000000
  shift_a : ∀ (c : ZMod p) x,a (σ c x)=a x
  shift_b : ∀ (c : ZMod p) x,b (σ c x)=b x
  left : ∀x,∑ y,(ν).weight (x,y)*(1+a x+b y)=(μ).weight x
  right : ∀y,∑ x,(ν).weight (x,y)*(1+a x+b y)=(μ).weight y

noncomputable def correction : Correction hn hp h3 w := Classical.choice (by
  obtain ⟨a,b,ha,hb,L,R⟩ := potentials hn hp h3 w
  refine ⟨⟨average a,average b,fun x=>(u1 p).abs_expect_le_const fun _=>ha _,fun x=>(u1 p).abs_expect_le_const fun _=>hb _,
    fun c=>average_shift c a,fun c=>average_shift c b,average_rows hn _ (raw_shift hn hp h3 w) a b L,?_⟩⟩
  intro y
  have eq := average_rows hn (fun y x=>(ν).weight (x,y)) (fun c y x=>raw_shift hn hp h3 w c x y) b a
    (fun y=>by simpa only [add_right_comm (1:ℝ)] using R y) y
  simpa only [add_right_comm (1:ℝ) (average b _)] using eq)

noncomputable def corrected (D : Correction hn hp h3 w) : FiniteLaw (Y p×Y p) where
  weight z := (ν).weight z*(1+D.a z.1+D.b z.2)
  nonneg z := mul_nonneg ((ν).nonneg _) (by linarith [(abs_le.mp (D.small_a z.1)).1,(abs_le.mp (D.small_b z.2)).1])
  total := by rw [Fintype.sum_prod_type];simp only [D.left,(μ).total]

theorem corrected_shift (D : Correction hn hp h3 w) (c : ZMod p) (x y : Y p) :
    (corrected hn hp h3 w D).weight (σ c x,σ c y)=(corrected hn hp h3 w D).weight (x,y) := by
  change (ν).weight (σ c x,σ c y)*(1+D.a (σ c x)+D.b (σ c y))=_
  rw [raw_shift,D.shift_a,D.shift_b];rfl

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
