module

public import Supplement.SelectedHistogramMasks

/-! Byte-parallel population counts for replaying the histogram. The three
mask-and-add operations count the bits in each byte independently. Reduction
modulo 255 then sums the bytes when fewer than 255 positions are present. -/
@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.WordCount

open Masks

def repeatByte : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => b + 256 * repeatByte n b

def layer (n low high shift x : ℕ) : ℕ :=
  (x &&& repeatByte n low) + (x &&& repeatByte n high) / 2^shift

def lanes (n x : ℕ) : ℕ := layer n 15 240 4 (layer n 51 204 2 (layer n 85 170 1 x))

def count (n x : ℕ) : ℕ := lanes n x % 255

private theorem and_bytes (a b h k : ℕ) (ha : a < 256) (hb : b < 256) :
    (a+256*h) &&& (b+256*k) = (a &&& b) + 256*(h &&& k) := by
  have hl := Nat.and_mod_two_pow (a:=a+256*h) (b:=b+256*k) (n:=8)
  have hh := Nat.shiftRight_and_distrib (a:=a+256*h) (b:=b+256*k) (i:=8)
  simp only [Nat.shiftRight_eq_div_pow,show 2^8=256 by decide, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hl hh
  simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 256),Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb,Nat.zero_add] at hh
  have := Nat.mod_add_div ((a+256*h) &&& (b+256*k)) 256
  omega

private theorem layer_cons (n lo hi d a b : ℕ) (ha : a < 256) (hl : lo < 256) (hh : hi < 256)
    (hd : 2^d ∣ hi) :
    layer (n+1) lo hi d (a+256*b) = layer 1 lo hi d a + 256*layer n lo hi d b := by
  simp only [layer,repeatByte,Nat.mul_zero,Nat.add_zero,and_bytes _ _ _ _ ha hl,and_bytes _ _ _ _ ha hh]
  have hdrep : 2^d ∣ repeatByte n hi := by
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => exact dvd_add hd (dvd_mul_of_dvd_right ih _)
  have hmask : 2^d ∣ b &&& repeatByte n hi := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.and_mod_two_pow,Nat.mod_eq_zero_of_dvd hdrep,Nat.and_zero]
  obtain ⟨v,hv⟩ := hmask
  rw [hv,show 256*(2^d*v)=2^d*(256*v) by ring,
    Nat.add_mul_div_left _ _ (by positivity : 0<2^d),Nat.mul_div_cancel_left _ (by positivity : 0<2^d)]
  ring

def indices (width bits : ℕ) := (List.range width).filter bits.testBit

theorem labels_eq (s width bits : ℕ) :
    labels s (width,bits) = (indices width bits).map (fun i => s+4*i) := by
  have h : List.range' s width 4 = (List.range width).map (fun i => s+4*i) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [Nat.mul_comm]
  rw [labels,h,List.filter_map]
  simp only [indices,Function.comp_def,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<4)]

private theorem indices_mod (n x : ℕ) : indices n (x%2^n) = indices n x := by
  unfold indices
  apply List.filter_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true (List.mem_range.mp hi),Bool.true_and]

theorem labels_split (s a c b : ℕ) :
    labels s (a+c,b) = labels s (a,b) ++ labels (s+4*a) (c,b >>> a) := by
  unfold labels
  simp only [← List.range'_append,List.filter_append]
  congr 1
  apply List.filter_congr
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hp
  rw [Nat.testBit_shiftRight,show (s+4*a+4*i-s)/4=a+(s+4*a+4*i-(s+4*a))/4 by omega]

private theorem indices_split (a b x : ℕ) :
    indices (a+b) x = indices a x ++ (indices b (x >>> a)).map (a+·) := by
  simp only [indices,List.range_add,List.filter_append,List.filter_map,Function.comp_def]
  rw [show (x >>> a).testBit = (fun i => x.testBit (a+i)) from funext (fun _ => Nat.testBit_shiftRight _)]

private theorem byte_stages : ∀ a : Fin 256,
    layer 1 85 170 1 a < 256 ∧ layer 1 51 204 2 (layer 1 85 170 1 a) < 256 ∧
    lanes 1 a = (indices 8 a).length := by decide +kernel

private theorem lanes_cons (n x : ℕ) :
    lanes (n+1) x = lanes 1 (x%256) + 256*lanes n (x/256) := by
  set a := x%256
  have ha : a < 256 := Nat.mod_lt _ (by decide)
  have h := byte_stages ⟨a,ha⟩
  have he : a + 256 * (x/256) = x := Nat.mod_add_div _ _
  unfold lanes
  nth_rw 1 [← he]
  rw [layer_cons _ _ _ _ _ _ ha (by decide) (by decide) (by decide),
    layer_cons _ _ _ _ _ _ h.1 (by decide) (by decide) (by decide),
    layer_cons _ _ _ _ _ _ h.2.1 (by decide) (by decide) (by decide)]

private theorem count_eq_mod (n x : ℕ) : count n x = (indices (8*n) x).length % 255 := by
  induction n generalizing x with
  | zero => simp [count,lanes,layer,repeatByte,indices]
  | succ n ih =>
    have hb := (byte_stages ⟨x%256,Nat.mod_lt _ (by decide)⟩).2.2
    have hi := indices_mod 8 x
    change indices 8 (x%256) = indices 8 x at hi
    change lanes 1 (x%256) = (indices 8 (x%256)).length at hb
    rw [hi] at hb
    rw [count,lanes_cons,hb,show 8*(n+1)=8+8*n by omega,indices_split,
      List.length_append,List.length_map, Nat.shiftRight_eq_div_pow,show 2^8=256 by decide]
    have he : ∀ a b : ℕ, (a+256*b)%255 = (a+b%255)%255 := by omega
    rw [he,← count,ih,Nat.add_mod_mod]

/-- Sixteen bytes fit without wraparound in the final reduction modulo 255. -/
theorem count_eq_length {n : ℕ} (hn : n ≤ 16) (s x : ℕ) :
    count n x = (labels s (8*n,x)).length := by
  rw [count_eq_mod,labels_eq,List.length_map,Nat.mod_eq_of_lt]
  have h : (indices (8*n) x).length ≤ 8*n := by
    simpa only [indices,List.length_range] using List.length_filter_le x.testBit (List.range (8*n))
  omega

end Sarkozy.PaperNumbers.HistogramReplay.WordCount
