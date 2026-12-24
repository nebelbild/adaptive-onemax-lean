import OneMax.Local.Movement
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n : ℕ}

/-- Copy the target on visited sites and set the remaining bits to zero. -/
def known (E : Finset (Fin n)) (z : Bits n) := reset E (zeroBits n) z

lemma mismatch (x z : Bits n) : score x z + (dist x z:ℤ) = n := by
  rw [score,dist,Nat.cast_sum,← sum_add_distrib]
  trans ∑ _ : Fin n, (1:ℤ)
  · apply sum_congr rfl
    intro i _
    split <;> norm_num
  simp

/-- The current parent's score determines the last unknown bit. -/
theorem baseline_decision (E : Finset (Fin n)) (z : Bits n) (i : Fin n) (hi : i ∉ E) :
    let p := known E z
    let y := Function.update p i true
    let next := known (insert i E) z
    dist y p = 1 ∧
    next = (if E.card+1 = n then if score p z = n then p else y
      else if score p z < score y z then y else p) ∧
    score p z ≤ score next z := by
  intro p y nxt
  have hz : p i = false := if_neg hi
  have hy : y i = true := Function.update_self ..
  have he (j) (hj : j ≠ i) : y j = p j := Function.update_of_ne hj _ _
  have hd : dist y p = 1 := by
    unfold dist
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [hz,hy]
    · intro j _ hj; simp [he j hj]
  have hs : score y z - score p z = if z i then 1 else -1 := by
    rw [score,score,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
    · cases h : z i <;> norm_num [hy,hz,h]
    intro j _ hj; simp [he j hj]
  have change : nxt = if z i then y else p := by
    funext j
    by_cases hj : j = i
    · subst j
      have hc : nxt i = z i := if_pos (mem_insert_self ..)
      cases h : z i <;> simp [hc,h,hz,hy]
    have hc : nxt j = p j := by simp [nxt,p,known,reset,hj]
    split <;> simp [he j hj,hc]
  have last (h : E.card+1 = n) : score p z = n ↔ z i = false := by
    rw [perfect]
    constructor
    · intro e; exact (congrFun e i).symm.trans hz
    intro hx
    have hall : insert i E = univ := eq_univ_of_card _ (by rw [card_insert_of_notMem hi,h,Fintype.card_fin])
    funext j
    rcases mem_insert.mp (show j ∈ insert i E by simp [hall]) with he'|he'
    · rw [he',hz,hx]
    exact if_pos he'
  refine ⟨hd,?_,?_⟩
  · rw [change]
    by_cases h : E.card+1 = n
    · simp only [if_pos h,last h]; cases z i <;> simp
    rw [if_neg h]
    cases h' : z i <;> norm_num [h'] at hs ⊢
    · intro; omega
    · intro; omega
  rw [change]
  split_ifs with h
  · simp [h] at hs; omega
  exact le_rfl

lemma baseline_finished (z : Bits n) : known univ z = z := by
  funext i; exact if_pos (mem_univ i)

lemma baseline_price (hn : 0 < n) :
    1 + ((range n).filter fun j => j+1 ≠ n).card = n := by
  have eq : ((range n).filter fun j => j+1 ≠ n) = range (n-1) := by
    ext; simp; omega
  rw [eq,card_range]; omega

end OneMax.Local
