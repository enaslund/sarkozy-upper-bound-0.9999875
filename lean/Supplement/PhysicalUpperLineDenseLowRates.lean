module

public import Supplement.PhysicalUpperLineDenseSelectedCorrection
public import Supplement.PhysicalUpperLineDenseHighRows

/-! Prime-dependent insertion rates for the low LR/RL price comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Rates
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings
open Nine.Soft.Stars.Insertion (budget)

def Near (r c x : ℝ) : Prop := 1-c*r≤x ∧ x≤1+c*r

theorem abs_iff (r c x : ℝ) : Near r c x ↔ |x-1|≤c*r := by
  rw [abs_le]
  unfold Near
  constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith

theorem radius {p : ℕ} (hp : P3≤p) : 0≤rp p ∧ rp p≤1/13500000 := by
  have h : (13500000:ℝ)^2≤p := by exact_mod_cast ((by decide : (13500000:ℕ)^2≤P3).trans hp)
  have h0 : 0≤(p:ℝ) := by positivity
  have s := (Real.le_sqrt (by norm_num : (0:ℝ)≤13500000) h0).mpr h
  exact ⟨by unfold rp; positivity,by rw [rp,←one_div]; exact one_div_le_one_div_of_le (by norm_num) s⟩

theorem ratio {p : ℕ} (hp : P3≤p) {a b d x y : ℝ} (out : Near (rp p) a x) (den : Near (rp p) b y)
    (b0 : 0≤b) (d0 : 0≤d) (pos : b* (1/13500000)<1) (gate : a+b≤d*(1-b*(1/13500000))) :
    Near (rp p) d (x/y) := by
  let r:=rp p
  have rr:=radius hp
  have loss := mul_le_mul_of_nonneg_left rr.2 b0
  have fy : 1-b*(1/13500000)≤y := (sub_le_sub_left loss 1).trans den.1
  have y0 : 0<y := lt_of_lt_of_le (by linarith only [pos]) fy
  have dist : |x-y|≤(a+b)*r := by
    rw [abs_le]
    rcases out with ⟨l,h⟩
    rcases den with ⟨L,H⟩
    dsimp only [r]
    constructor <;> linarith only [l,h,L,H]
  apply (abs_iff ..).mpr
  rw [div_sub_one y0.ne',abs_div,abs_of_pos y0,div_le_iff₀ y0]
  exact dist.trans ((mul_le_mul_of_nonneg_right (gate.trans (mul_le_mul_of_nonneg_left fy d0)) rr.1).trans_eq (by ring))

theorem diff {p : ℕ} (hp : P3≤p) {a b d x y m : ℝ} (m0 : 0 ≤ m) (hx : Near (rp p) a x)
    (hy : Near (rp p) b y) (b0 : 0≤b) (d0 : 0≤d) (pos : b*(1/13500000)<1)
    (gate : a+b≤d*(1-b*(1/13500000))) : |m*x-m*y|≤(d*rp p)*(m*y) := by
  have u := (abs_iff ..).mp (ratio hp hx hy b0 d0 pos gate)
  have y0 : 0<y := by
    have := mul_le_mul_of_nonneg_left (radius hp).2 b0
    linarith only [pos,this,hy.1]
  rw [div_sub_one y0.ne',abs_div,abs_of_pos y0,div_le_iff₀ y0] at u
  rw [←mul_sub,abs_mul,abs_of_nonneg m0]
  exact (mul_le_mul_of_nonneg_left u m0).trans_eq (by ring)

private theorem budget_eq {p : ℕ} (hp : 0<p) (c : ℕ×ℕ) :
    budget p c=(c.1:ℝ)*rp p+(c.2:ℝ)*(rp p)^2 := by
  have h0 : 0<(p:ℝ) := by exact_mod_cast hp
  have r0 := Real.sqrt_pos.mpr h0
  unfold budget rp
  field_simp
  nlinarith only [congrArg (fun q : ℝ=> (c.1:ℝ)*q*Real.sqrt p) (Real.sq_sqrt h0.le),
    congrArg (fun q : ℝ=>(c.2:ℝ)*q) (Real.sq_sqrt h0.le)]

private theorem prices {p : ℕ} (hp : P3≤p) (c : ℕ×ℕ) (q : ℕ)
    (gate : ((c.1:ℝ)+c.2*(1/13500000))*(1+q*(1/13500000))≤q) :
    1-(q:ℝ)*rp p≤1-budget p c ∧ Real.exp (budget p c)≤1+q*rp p := by
  let r:=rp p
  let B:=budget p c
  let t:ℝ:=q*r
  have rr:=radius hp
  have t0 : 0≤t := mul_nonneg (Nat.cast_nonneg _) rr.1
  have bn : B=((c.1:ℝ)+c.2*r)*r := (budget_eq (lt_of_lt_of_le (by decide : 0<P3) hp) c).trans (by dsimp [r]; ring)
  have rn : 0≤r := rr.1
  have bn0 : 0≤B := by rw [bn]; positivity
  have cap : B*(1+t)≤t := by
    rw [bn]
    have a := add_le_add_right (mul_le_mul_of_nonneg_left rr.2 (Nat.cast_nonneg c.2 : (0:ℝ)≤c.2)) (c.1:ℝ)
    have b := add_le_add_right (mul_le_mul_of_nonneg_left rr.2 (Nat.cast_nonneg q : (0:ℝ)≤q)) 1
    have h := (mul_le_mul a b (by positivity) (by positivity)).trans gate
    exact (le_of_eq (by ring : ((c.1:ℝ)+c.2*r)*r*(1+t) = (((c.1:ℝ)+c.2*r)*(1+t))*r)).trans
      (mul_le_mul_of_nonneg_right h rr.1)
  have pay : 1-B≤Real.exp (-B) := by linarith only [Real.add_one_le_exp (-B)]
  have m := mul_le_mul_of_nonneg_left pay (show 0≤1+t by linarith)
  have hi : 1≤(1+t)*Real.exp (-B) := by linarith only [cap,m]
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hi
  exact ⟨by change 1-t≤1-B; nlinarith only [cap,mul_nonneg bn0 t0],hi⟩

variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem half (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (s : Bool) :
    Near (rp p) 30 (Insertion.External.halfMass p s) := by
  have b:=Insertion.External.half_price h3 w s _ _ (Insertion.External.half_order s)
  have q:=prices hp Insertion.External.halfCost 30 (by norm_num [Insertion.External.halfCost])
  exact ⟨q.1.trans b.1,b.2.trans q.2⟩

private theorem unscale {p : ℕ} (hp : P3≤p) {M r a b : ℝ} (hm : Near (rp p) 30 M)
    (h : Near (rp p) a (M*r)) (b0 : 0≤b) (gate : a+30≤b*(1-30*(1/13500000))) : Near (rp p) b r := by
  have q:=ratio hp h hm (by norm_num) b0 (by norm_num) gate
  have m0 : 0<M := by linarith only [hm.1,(radius hp).2]
  rwa [mul_comm M r,mul_div_cancel_right₀ _ m0.ne'] at q

private theorem inj {x : I→ZMod p} (hx : x∈injLabellings (ZMod p) (halfGraph s)) : Function.Injective x :=
  fun {i j} h=>((mem_injLabellings_iff_feasible _ _).mp hx).1 i (mem_univ _) j (mem_univ _) h

theorem old_row (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G s)).Nonempty)
    (x : I→ZMod p) (hx : x∈injLabellings (ZMod p) (halfGraph s)) :
    Near (rp p) 3100 (Insertion.row (halfLaw hn) (original s) x false) := by
  have b:=Insertion.External.scaled_price h3 w hn (original s) (Insertion.old_edges s).1 x (inj hx) _ _ (Insertion.External.old_order s)
  dsimp only at b
  rw [funext (Insertion.External.single_kernel (original s) x)] at b
  have q:=prices hp Insertion.External.oldCost 3062 (by norm_num [Insertion.External.oldCost])
  exact unscale hp (half hp h3 w s) ⟨q.1.trans b.1,b.2.trans q.2⟩ (by norm_num) (by norm_num)
  
theorem new_row (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (x : I→ZMod p)
    (hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))) (flip : Bool) :
    Near (rp p) 3600 (Insertion.row (halfLaw hn) (component v a) x flip) := by
  let D:=component v a
  have b:=Insertion.External.scaled_price h3 w hn (Insertion.oriented flip D)
    (Insertion.External.flip_unit D (Insertion.External.component_unit v a) flip) x (inj hx) _ _ (Insertion.External.single_order v a flip)
  have eq : Insertion.External.kernel (Insertion.oriented flip D) x = fun y=>if flip then Insertion.channelH D y x else Insertion.channelH D x y := by
    funext y
    cases flip
    · exact Insertion.External.single_kernel D x y
    · exact Insertion.External.flip_kernel h3 D x y
  dsimp only at b
  rw [eq] at b
  have q:=prices hp Insertion.External.singleCost 3558 (by norm_num [Insertion.External.singleCost])
  exact unscale hp (half hp h3 w _) ⟨q.1.trans b.1,b.2.trans q.2⟩ (by norm_num) (by norm_num)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Rates
