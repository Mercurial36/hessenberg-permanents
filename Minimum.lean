import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith

open Finset
namespace Hessenberg

abbrev Seq := ℕ → ℕ

-- w i is the weight of a block of length i+1.
def P (w : Seq) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i ∈ range (n+1), w i * P w (n-i)
termination_by n => n
decreasing_by omega

def A : Seq := fun i => i+2
def B : Seq := fun i => if i = 0 then 1 else 6*2^(i-1)
def weight (b : ℕ) (x : Seq) : Seq := fun i => x i * b^i

lemma head (w : Seq) (n : ℕ) :
    P w (n+1) = w 0 * P w n + ∑ i ∈ range n, w (i+1) * P w (n-1-i) := by
  rw [P, sum_range_succ', Nat.sub_zero, add_comm]
  simp only [Nat.sub_sub, Nat.add_comm 1]

lemma stepA (n : ℕ) :
    P A (n+2) = 2 * P A (n+1) + (P A (n+1) + ∑ i ∈ range (n+1), P A (n-i)) := by
  rw [head A (n+1), Nat.add_sub_cancel, show A 0 = 2 from rfl]
  congr 1
  conv => rhs; lhs; rw [P]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold A
  ring

theorem recurrence (n : ℕ) :
    P A (n+3) + 2*P A (n+1) = 4*P A (n+2) := by
  have h := stepA (n+1)
  rw [sum_range_succ', Nat.sub_zero] at h
  simp only [Nat.succ_sub_succ_eq_sub] at h
  have g := stepA n
  change P A (n+3) = 2*P A (n+2) + (P A (n+2) + ((∑ i ∈ range (n+1), P A (n-i)) + P A (n+1))) at h
  omega

lemma stepB (n : ℕ) : P B (n+2) = 3*P B (n+1) + 4*P B n := by
  have h := head B n
  have g := head B (n+1)
  rw [Nat.add_sub_cancel, sum_range_succ', Nat.sub_zero] at g
  have eq : (∑ i ∈ range n, B (i+1+1) * P B (n-(i+1))) =
      2 * ∑ i ∈ range n, B (i+1) * P B (n-1-i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [B, Nat.sub_sub, Nat.add_comm 1, pow_succ]
    ring
  rw [eq] at g
  simp only [show B 0 = 1 from rfl, show B 1 = 6 from rfl, one_mul] at h g
  linarith



lemma grow {w : Seq} (hw : 1 ≤ w 0) : Monotone (P w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [head w n]
  exact le_trans (Nat.le_mul_of_pos_left _ hw) (Nat.le_add_right _ _)

lemma lowerB (n : ℕ) : P A (n+2) ≤ P B (n+2) := by
  have init : P A 2 = 7 ∧ P B 2 = 7 ∧ P A 1 = 2 ∧ P B 1 = 1 := by
    simp [P, sum_range_succ, A, B]
  have bd (m : ℕ) : P A (m+2) ≤ 4*P A (m+1) := by
    cases m with
    | zero => change P A 2 ≤ 4*P A 1; omega
    | succ i => change P A (i+3) ≤ 4*P A (i+2); have := recurrence i; omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => change P A 2 ≤ P B 2; omega
    | 1 => change P A 3 ≤ P B 3; have h := recurrence 0; have g := stepB 1; norm_num at h g; omega
    | m+2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m+1) (by omega)
      have h3 := bd (m+1)
      have h4 := recurrence (m+1)
      have h5 := stepB (m+2)
      linarith!

def Dominates (v w : Seq) (N : ℕ) :=
  ∀ m ≤ N, (∑ i ∈ range m, v i) ≤ ∑ i ∈ range m, w i

lemma compare {v w : Seq} (hv : 1 ≤ v 0) (N : ℕ) (d : Dominates v w N) :
    P v N ≤ P w N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => simp [P]
    | succ n =>
      have aux (m : ℕ) (hm : m ≤ n+1) :
          (∑ i ∈ range m, v i * P v (n-i)) + (∑ i ∈ range m, w i) * P v (n+1-m) ≤
          (∑ i ∈ range m, w i * P v (n-i)) + (∑ i ∈ range m, v i) * P v (n+1-m) := by
        induction m with
        | zero => simp
        | succ m ind =>
          have a := ind (by omega)
          have b := d m (by omega)
          have c := grow hv (show n-m ≤ n+1-m by omega)
          simp only [sum_range_succ, Nat.succ_sub_succ_eq_sub, add_mul]
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le b
          rw [ht, add_mul] at a ⊢
          have ct := Nat.mul_le_mul_left t c
          omega
      rw [P, P]
      refine le_trans ?_ (sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i)
        (ih (n-i) (by omega) (fun m hm => d m (by omega)))))
      have a := aux (n+1) le_rfl
      have b := Nat.mul_le_mul_right (P v (n+1-(n+1))) (d (n+1) le_rfl)
      omega



lemma leastSum (m : ℕ) (s : Finset ℕ) (card : s.card = m) (lb : ∀ a ∈ s, 2 ≤ a) :
    (∑ i ∈ range m, A i) ≤ ∑ a ∈ s, a := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have h : s.Nonempty := card_pos.mp (by omega)
    let t := s.max' h
    have ht : t ∈ s := max'_mem _ _
    have hi : m+2 ≤ t := by
      have sub : s ⊆ Icc 2 t := fun a ha => mem_Icc.mpr ⟨lb a ha, le_max' _ _ ha⟩
      have hc := card_le_card sub
      rw [Nat.card_Icc] at hc
      omega
    rw [sum_range_succ, ← sum_erase_add _ _ ht]
    exact Nat.add_le_add (ih (s.erase t) (by rw [card_erase_of_mem ht, card]; omega)
      (fun a ha => lb a (mem_erase.mp ha).2)) hi

theorem minimum {b N : ℕ} {x : Seq} (hn : 2 ≤ N) (hb : 1 ≤ b)
    (hx : ∀ i < N, 1 ≤ x i) (hd : ∀ i < N, x i ≠ b)
    (hi : Set.InjOn x (↑(range N) : Set ℕ)) :
    P A N ≤ P (weight b x) N := by
  have x0 := hx 0 (by omega)
  have x1 := hx 1 (by omega)
  have d0 := hd 0 (by omega)
  have d1 := hd 1 (by omega)
  have ne : x 0 ≠ x 1 := by
    intro he
    have := hi (show 0 ∈ range N from mem_range.mpr (by omega)) (show 1 ∈ range N from mem_range.mpr (by omega)) he
    omega
  by_cases h : b = 1
  · subst b
    apply compare (by decide)
    intro m hm
    have inj : Set.InjOn x (↑(range m) : Set ℕ) :=
      hi.mono (fun i h => mem_range.mpr (lt_of_lt_of_le (mem_range.mp h) hm))
    simp only [weight, one_pow, mul_one]
    have th := leastSum m ((range m).image x) (by rw [card_image_of_injOn inj, card_range])
      (by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have l := lt_of_lt_of_le (mem_range.mp hi) hm
        have := hx i l
        have := hd i l
        omega)
    rw [sum_image inj] at th
    exact th
  have b2 : 2 ≤ b := by omega
  by_cases one : x 0 = 1
  · have base : 6 ≤ x 1 * b := by
      by_cases h2 : b = 2
      · rw [h2]; omega
      exact le_trans (show 6 ≤ 2*3 by decide) (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_comm 2 m] at *
    refine le_trans (lowerB m) (compare (by decide) _ ?_)
    intro t ht
    apply sum_le_sum
    intro i hit
    have li := lt_of_lt_of_le (mem_range.mp hit) ht
    have xi := hx i li
    have di := hd i li
    match i with
    | 0 => simp [B, weight, one]
    | 1 => simpa [B, weight] using base
    | i+2 =>
      have neq : x (i+2) ≠ 1 := by
        intro h
        have he := hi (show i+2 ∈ range (m+2) from mem_range.mpr li) (show 0 ∈ range (m+2) from mem_range.mpr (by omega)) (h.trans one.symm)
        omega
      have step : 12 ≤ x (i+2) * b^2 := by
        by_cases he : b = 2
        · rw [he]; omega
        exact le_trans (show 12 ≤ 2*3^2 by decide)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
      have hh := Nat.mul_le_mul step (Nat.pow_le_pow_left b2 i)
      change 6 * 2^(i+1) ≤ x (i+2) * b^(i+2)
      rw [pow_add b i 2, pow_succ 2 i]
      linarith only [hh]
  apply compare (by decide)
  intro m hm
  have two : 5 ≤ x 0 + x 1 * b := by
    by_cases u : x 1 = 1
    · rw [u, one_mul]
      omega
    by_cases v : b = 2
    · rw [v]; omega
    have := Nat.mul_le_mul (show 2 ≤ x 1 by omega) (show 3 ≤ b by omega)
    omega
  have later (i : ℕ) (l : i+2 < N) : A (i+2) ≤ weight b x (i+2) := by
    have pow : i+2+2 ≤ b^(i+2) := by
      induction i with
      | zero => exact Nat.pow_le_pow_left b2 2
      | succ j ih =>
        rw [pow_succ]
        have := Nat.mul_le_mul (ih (by omega)) b2
        omega
    exact le_trans pow (Nat.le_mul_of_pos_left _ (hx _ l))
  induction m with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, sum_range_succ]
    match i with
    | 0 => simp [A, weight]; omega
    | 1 => simp [A, weight]; omega
    | j+2 => exact Nat.add_le_add (ih (by omega)) (later j (by omega))

end Hessenberg
#print axioms Hessenberg.minimum
#print axioms Hessenberg.recurrence
