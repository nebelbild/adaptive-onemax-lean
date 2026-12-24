import OneMax.Local.Walk

namespace OneMax.Local
namespace Certificate

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
abbrev Idx := Fin 32

/-- Rows F, G and J₀. Index zero is the zero row in every dimension.
The leftmost unknown block occupies the least significant bits. -/
def rowAt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, i =>
    let k := t * 2^(t-1)
    let m := 2^t - 1
    let v := (2^k - 1) * 2^k
    let b := 2^(2*k+m)
    if i = 0 then 0 else if i ≤ m then
      let a := rowAt t i
      a + a*2^k + 2^(2*k+i-1)
    else if i ≤ 2*m then
      let a := rowAt t (i-m)
      a + (v - a*2^k) + b
    else v + b

def raw (i : Idx) : ℕ := rowAt 5 i.val
def digit (x j : ℕ) : Bool := (x >>> j) &&& 1 == 1
def word (x : ℕ) : Bits 80 := fun i => digit x i.val
def mask (i : Idx) : Bits 80 := word (raw i)

def hd (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => hd x y k + if digit x k = digit y k then 0 else 1

lemma hd_eq (x y : ℕ) : hd x y 80 = dist (word x) (word y) := by
  suffices aux : ∀ k, hd x y k = ∑ j : Fin k, (if digit x j.val = digit y j.val then 0 else 1)
      from aux 80
  intro k
  induction k with
  | zero => simp [hd]
  | succ k ih => rw [hd, ih, Fin.sum_univ_castSucc]; rfl

def u (i : Idx) : ℕ :=
  if i.val = 0 then 8 else if i.val ≤ 4 then 15 else if i.val ≤ 7 then 11
  else if i.val ≤ 11 then 13 else if i.val ≤ 15 then 9 else if i.val ≤ 19 then 14
  else if i.val ≤ 22 then 10 else if i.val ≤ 26 then 12 else 8

abbrev Cut := ℕ × ℕ × ℕ
def cuts : List Cut := [(5,7,4),(12,14,4),(20,22,4),(27,29,4),(8,15,2),(23,30,2),(16,31,5)]
def inside (C : Cut) (i : Idx) : Bool := C.1 ≤ i.val && i.val ≤ C.2.1
def crossing (i j : Idx) (C : Cut) : ℕ := if inside C i = inside C j then 0 else C.2.2

lemma edges : ∀ i j : Idx, i ≠ j →
    u i + u j + (cuts.map (crossing i j)).sum ≤ dist (mask i) (mask j) := by
  unfold mask
  simp_rw [← hd_eq]
  decide +kernel

lemma positive : ∀ i, 0 < u i := by decide +kernel

lemma endpoint : ∀ i, u i + (cuts.map fun C => if inside C i then C.2.2 else 0).sum ≤ 19 := by
  decide +kernel

end Certificate
end OneMax.Local
