module

public import Supplement.SelectedMiddleL20PrivatePin
public import Supplement.SelectedMiddleL20Completions

/-! Exact disintegration of each independent rectangle half at either
coordinate of its physical uniform distinct pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime]

/-- A total chart, using a fixed distinct pair off the conditional support. -/
def pack (i : Fin 2) (t s : ZMod p) : PairT (ZMod p) :=
  if h : t=s then ⟨(0,1),zero_ne_one⟩ else
  if i=0 then ⟨(t,s),h⟩ else ⟨(s,t),Ne.symm h⟩

theorem pack_ends (i : Fin 2) {t s : ZMod p} (h : s≠t) :
    Completions.ends (pack i t s) i=t ∧ Completions.ends (pack i t s) (1-i)=s := by
  fin_cases i <;> simp [pack,Ne.symm h,Completions.ends]

theorem other_expect (t : ZMod p) (g : ZMod p→ℝ) :
    (other t).expect g=(∑ s, if s≠t then g s else 0)/((p:ℝ)-1) := by
  rw [other,L20Cap.condLaw_expect,other_mass,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  have hx (s : ZMod p) : (if s≠t then (1:ℝ) else 0)*g s=(if s≠t then g s else 0) := by split_ifs <;> simp
  simp_rw [hx]
  have h1 : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hp : (p:ℝ)≠0 := by linarith
  field_simp

theorem other_congr (t : ZMod p) {f g : ZMod p→ℝ} (h : ∀ s,s≠t → f s=g s) :
    (other t).expect f=(other t).expect g := by
  rw [other_expect,other_expect]
  congr 1; apply sum_congr rfl; intro s _; split_ifs with hs
  · exact h s hs
  · rfl

variable [Nonempty (PairT (ZMod p))]

/-- The pinned coordinate is uniform and its mate has the uniform
off-diagonal law, for either choice of orientation of the distinct pair. -/
theorem disintegrate_pair (i : Fin 2) (f : PairT (ZMod p)→ℝ) :
    pairLaw.expect f=(fieldLaw p).expect (fun t => (other t).expect (fun s => f (pack i t s))) := by
  let H (a b : ZMod p) : ℝ := if h : a=b then 0 else f ⟨(a,b),h⟩
  have hd (a : ZMod p) : H a a=0 := by simp [H]
  have hsum : pairLaw.expect f=(∑ a, ∑ b, H a b)/((p:ℝ)*(p-1)) := by
    have hr := pairLaw_expect (fun ab : ZMod p×ZMod p => H ab.1 ab.2)
    rw [ZMod.card] at hr
    simp only [hd,sum_const_zero,sub_zero] at hr
    refine Eq.trans (FiniteLaw.expect_congr _ (fun b => ?_)) hr
    simp [H,b.property]
  rw [hsum,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  simp_rw [other_expect]
  rw [←sum_div,div_div]
  have h0 (t s : ZMod p) : (if s≠t then f (pack 0 t s) else 0)=H t s := by
    by_cases he : t=s <;> simp [H,pack,he,ne_comm]
  have h1 (t s : ZMod p) : (if s≠t then f (pack 1 t s) else 0)=H s t := by
    by_cases he : t=s <;> simp [H,pack,he,eq_comm]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · simp_rw [h0]; rw [mul_comm (p:ℝ)]
  · simp_rw [h1]; rw [sum_comm,mul_comm (p:ℝ)]

variable [Nonempty (CoreT (ZMod p))]

noncomputable def fullLaw (p : ℕ) [Fact p.Prime] [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))] :=
  (coreLaw (F:=ZMod p)).product (pairLaw (F:=ZMod p))

noncomputable def sliceLaw (t : ZMod p) := (coreLaw (F:=ZMod p)).product (other t)

def unpack (i : Fin 2) (t : ZMod p) (x : CoreT (ZMod p)×ZMod p) := (x.1,pack i t x.2)

theorem disintegrate (i : Fin 2) (f : CoreT (ZMod p)×PairT (ZMod p)→ℝ) :
    (fullLaw p).expect f=(fieldLaw p).expect (fun t => (sliceLaw t).expect (fun x => f (unpack i t x))) := by
  rw [fullLaw,FiniteLaw.expect_product]
  simp_rw [disintegrate_pair i]
  rw [Cuts.expect_comm]
  apply FiniteLaw.expect_congr; intro t
  rw [sliceLaw,FiniteLaw.expect_product]
  rfl

omit [Nonempty (PairT (ZMod p))] in
theorem slice_congr (t : ZMod p) {f g : CoreT (ZMod p)×ZMod p→ℝ} (h : ∀ x,x.2≠t → f x=g x) :
    (sliceLaw t).expect f=(sliceLaw t).expect g := by
  simp only [sliceLaw,FiniteLaw.expect_product]
  apply FiniteLaw.expect_congr; intro C
  exact other_congr t (fun s hs => h (C,s) hs)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
