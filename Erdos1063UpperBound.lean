/-
  Standalone Lean 4.36.0 Kernel-Verified Upper Bound for Erdős Problem #1063
  (FormalConjectures/ErdosProblems/1063.lean: `erdos_1063.better_upper`)

  Main Theorem (`erdos_1063_of_prime_in_interval`):
    For every k ≥ 6 and every prime p with k/2 < p ≤ 2*(k-1)/3, there exists
    n ≥ 2k with
        n < 2 * lcm(1, ..., k - 1) + k
    such that all but one of n, n-1, ..., n-(k-1) divide choose(n, k).

  By Nagura's Theorem (1952) — for all x ≥ 25 there is a prime in (x, 6x/5) —
  such a prime p exists for every k ≥ 27, immediately yielding:
        n_k < 2 * lcm(1, ..., k - 1) + k = o(k * lcm(1, ..., k - 1)),
  improving Stijn Cambie's upper bound k * lcm(1, ..., k - 1) by a factor of k/2.

  Zero `sorry`, zero `native_decide`, zero Mathlib, standard axioms only.
-/

namespace Erdos1063UpperBound

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def lcmUpto : Nat → Nat
  | 0 => 1
  | m + 1 => Nat.lcm (lcmUpto m) (m + 1)

def fallProd (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => fallProd n m * (n - m)

def fallProdSkip (n skip : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => fallProdSkip n skip m * (if m = skip then 1 else n - m)

def riseProdSkip (M skip : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => riseProdSkip M skip m * (if m + 1 = skip then 1 else M + (m + 1))

def subProdSkip (M skip : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => subProdSkip M skip m * (if m + 1 = skip then 1 else M - (m + 1))

def factSkip2 (a b : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => factSkip2 a b m * (if m + 1 = a ∨ m + 1 = b then 1 else m + 1)

-- Basic positivity and divisibility

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem lcmUpto_pos (m : Nat) : 0 < lcmUpto m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (Nat.succ_pos m)

theorem dvd_lcmUpto {m j : Nat} (hj1 : 1 ≤ j) (hjm : j ≤ m) : j ∣ lcmUpto m := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold lcmUpto
    by_cases h : j = m + 1
    · rw [h]; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold choose
      rw [ih (by omega), ih (by omega)]

theorem fallProd_succ_left (n k : Nat) (hk : k ≤ n) :
    (n + 1) * fallProd n k = fallProd (n + 1) (k + 1) := by
  induction k with
  | zero => simp [fallProd]
  | succ k ih =>
    unfold fallProd
    have h1 : n + 1 - (k + 1) = n - k := by omega
    rw [h1, ← Nat.mul_assoc, ih (by omega)]

theorem choose_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * fact k = fallProd n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => omega
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact, fallProd]
    | succ k =>
      unfold choose fact
      have h1 : choose n k * ((k + 1) * fact k) = (k + 1) * (choose n k * fact k) := by
        rw [Nat.mul_left_comm]
      have h2 : choose n (k + 1) * ((k + 1) * fact k) = choose n (k + 1) * fact (k + 1) := rfl
      rw [Nat.add_mul, h1, h2, ih k (by omega)]
      by_cases hle : k + 1 ≤ n
      · rw [ih (k + 1) hle]
        have hstep : fallProd n (k + 1) = fallProd n k * (n - k) := rfl
        rw [hstep, Nat.mul_comm (fallProd n k) (n - k), ← Nat.add_mul (k + 1) (n - k) (fallProd n k)]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        exact fallProd_succ_left n k (by omega)
      · have heq : k = n := by omega
        subst heq
        rw [choose_eq_zero_of_lt (by omega), Nat.zero_mul, Nat.add_zero]
        exact fallProd_succ_left k k (Nat.le_refl k)

theorem fallProdSkip_eq_fallProd {n skip m : Nat} (h : m ≤ skip) :
    fallProdSkip n skip m = fallProd n m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold fallProdSkip fallProd
    have hne : m ≠ skip := by omega
    simp only [hne, ite_false]
    rw [ih (by omega)]

theorem fallProd_eq_mul_skip {n skip m : Nat} (h : skip < m) :
    fallProd n m = fallProdSkip n skip m * (n - skip) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold fallProd fallProdSkip
    by_cases hEq : m = skip
    · subst hEq
      simp only [ite_true, Nat.mul_one]
      rw [fallProdSkip_eq_fallProd (Nat.le_refl m)]
    · simp only [hEq, ite_false]
      rw [ih (by omega), Nat.mul_right_comm]

theorem dvd_choose_iff {n k i : Nat} (hi : i < k) (hk : k ≤ n) :
    (n - i) ∣ choose n k ↔ fact k ∣ fallProdSkip n i k := by
  have hpos : 0 < n - i := by omega
  have hfpos : 0 < fact k := fact_pos k
  have hcm := choose_mul_fact n k hk
  have hfs := fallProd_eq_mul_skip (n := n) hi
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : fallProdSkip n i k * (n - i) = (fact k * q) * (n - i) := by
      rw [← hfs, ← hcm, hq, Nat.mul_right_comm, Nat.mul_comm (n - i) (fact k), Nat.mul_right_comm]
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : choose n k * fact k = ((n - i) * q) * fact k := by
      rw [hcm, hfs, hq]
      rw [Nat.mul_assoc (fact k) q (n - i), Nat.mul_comm (fact k) (q * (n - i)),
          Nat.mul_comm q (n - i), Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hfpos h1

-- Prime arithmetic & smallest prime factor

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso; apply hnd; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((prime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ q, IsPrime q ∧ q ∣ n := by
  -- Strong induction on n
  have hstrong : ∀ m, 2 ≤ m → ∃ q, IsPrime q ∧ q ∣ m := by
    intro m
    refine Nat.strongRecOn m (fun m ih hm => ?_)
    by_cases hprim : ∀ d, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m, ⟨hm, hprim⟩, Nat.dvd_refl m⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := Classical.byContradiction fun hno => by
        apply hprim
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      obtain ⟨d, hd, hd1, hdm⟩ := hex
      have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have ⟨q, hqp, hqd⟩ := ih d (by omega) (by omega)
      exact ⟨q, hqp, Nat.dvd_trans hqd hd⟩
  exact hstrong n hn

theorem prime_sq_not_dvd_lcmUpto {p m : Nat} (hp : IsPrime p) (hsq : m < p * p) :
    ¬ (p * p ∣ lcmUpto m) := by
  induction m with
  | zero =>
    unfold lcmUpto; intro h; have h1 := Nat.dvd_one.mp h; have hp2 := hp.1
    have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    omega
  | succ m ih =>
    unfold lcmUpto
    intro h
    have h1 : ¬ (p * p ∣ lcmUpto m) := ih (by omega)
    have h2 : ¬ (p * p ∣ m + 1) := by
      intro hd; have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega
    have hmul : p * p ∣ lcmUpto m * (m + 1) := Nat.dvd_trans h (Nat.lcm_dvd_mul _ _)
    have hp_a : p ∣ lcmUpto m := Classical.byContradiction fun hna => by
      have hcop : Nat.Coprime (p * p) (lcmUpto m) :=
        (prime_coprime_of_not_dvd hp hna).mul_left (prime_coprime_of_not_dvd hp hna)
      exact h2 (hcop.dvd_of_dvd_mul_left hmul)
    have hp_b : p ∣ m + 1 := Classical.byContradiction fun hnb => by
      have hcop : Nat.Coprime (p * p) (m + 1) :=
        (prime_coprime_of_not_dvd hp hnb).mul_left (prime_coprime_of_not_dvd hp hnb)
      exact h1 (hcop.dvd_of_dvd_mul_right hmul)
    have hp_g : p ∣ Nat.gcd (lcmUpto m) (m + 1) := Nat.dvd_gcd hp_a hp_b
    have hp3 : p * (p * p) ∣ Nat.gcd (lcmUpto m) (m + 1) * Nat.lcm (lcmUpto m) (m + 1) :=
      Nat.mul_dvd_mul hp_g h
    rw [Nat.gcd_mul_lcm] at hp3
    obtain ⟨a', ha'⟩ := hp_a
    obtain ⟨b', hb'⟩ := hp_b
    rw [ha', hb'] at hp3
    have hp0 : 0 < p := by have := hp.1; omega
    have hp_ab : p ∣ a' * b' := by
      obtain ⟨t, ht⟩ := hp3
      refine ⟨t, ?_⟩
      have : p * (p * (a' * b')) = p * (p * (p * t)) := by
        calc p * (p * (a' * b')) = (p * a') * (p * b') := by
                rw [Nat.mul_assoc p a' (p * b'), Nat.mul_left_comm a' p b', ← Nat.mul_assoc]
          _ = p * (p * p) * t := ht
          _ = p * (p * (p * t)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hp0 (Nat.eq_of_mul_eq_mul_left hp0 this)
    rcases prime_dvd_mul hp hp_ab with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact h1 ⟨c, by rw [ha', hc, ← Nat.mul_assoc]⟩
    · exact h2 ⟨c, by rw [hb', hc, ← Nat.mul_assoc]⟩

-- Product bridges

theorem fallProdSkip_eq_M_mul_subProdSkip (M i m : Nat) (hi : 1 ≤ i) :
    fallProdSkip M i (m + 1) = M * subProdSkip M i m := by
  induction m with
  | zero =>
    have h0 : (0 : Nat) ≠ i := by omega
    simp [fallProdSkip, subProdSkip, h0]
  | succ m ih =>
    unfold fallProdSkip subProdSkip
    rw [ih, Nat.mul_assoc]

theorem fallProdSkip_zero_eq_subProdSkip (M m : Nat) :
    fallProdSkip M 0 (m + 1) = subProdSkip M 0 m := by
  induction m with
  | zero => simp [fallProdSkip, subProdSkip]
  | succ m ih =>
    unfold fallProdSkip subProdSkip
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ite_false]
    rw [ih]

theorem fallProd_add_eq_M_mul_riseProd (M m : Nat) (hM : 0 < M) :
    fallProd (M + m) (m + 1) = M * riseProdSkip M 0 m := by
  induction m with
  | zero => simp [fallProd, riseProdSkip]
  | succ m ih =>
    have h1 : M + (m + 1) = (M + m) + 1 := by omega
    rw [h1, ← fallProd_succ_left (M + m) (m + 1) (by omega), ih]
    have hstep : riseProdSkip M 0 (m + 1) = riseProdSkip M 0 m * (M + (m + 1)) := by
      simp [riseProdSkip]
    rw [hstep, ← h1, Nat.mul_left_comm, Nat.mul_comm (M + (m + 1)) (riseProdSkip M 0 m)]

theorem riseProdSkip_zero_eq_mul {M m s : Nat} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    riseProdSkip M 0 m = riseProdSkip M s m * (M + s) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold riseProdSkip
    have h0 : m + 1 ≠ 0 := by omega
    simp only [h0, ite_false]
    by_cases hEq : m + 1 = s
    · subst hEq
      simp only [ite_true, Nat.mul_one]
      have hsame : ∀ t, t ≤ m → riseProdSkip M (m + 1) t = riseProdSkip M 0 t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          unfold riseProdSkip
          have ha : t + 1 ≠ m + 1 := by omega
          have hb : t + 1 ≠ 0 := by omega
          simp only [ha, hb, ite_false]
          rw [iht (by omega)]
      rw [hsame m (Nat.le_refl m)]
    · simp only [hEq, ite_false]
      rw [ih (by omega), Nat.mul_right_comm]

theorem fallProdSkip_add_eq_riseProdSkip {M i m : Nat} (hM : 0 < M) (hi : i ≤ m) :
    fallProdSkip (M + m) i (m + 1) =
      (if i = m then 1 else M) * riseProdSkip M (m - i) m := by
  have hfull := fallProd_add_eq_M_mul_riseProd M m hM
  have hskip := fallProd_eq_mul_skip (n := M + m) (skip := i) (m := m + 1) (by omega)
  by_cases him : i = m
  · rw [him] at hskip ⊢
    simp only [ite_true, Nat.sub_self, Nat.one_mul]
    have hsub : M + m - m = M := by omega
    rw [hsub] at hskip
    have heq : fallProdSkip (M + m) m (m + 1) * M = riseProdSkip M 0 m * M := by
      rw [← hskip, hfull, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hM heq
  · simp only [him, ite_false]
    have hs1 : 1 ≤ m - i := by omega
    have hsm : m - i ≤ m := by omega
    have hr := riseProdSkip_zero_eq_mul (M := M) hs1 hsm
    have hsub : M + m - i = M + (m - i) := by omega
    rw [hsub] at hskip
    have hpos : 0 < M + (m - i) := by omega
    have heq : fallProdSkip (M + m) i (m + 1) * (M + (m - i)) =
        (M * riseProdSkip M (m - i) m) * (M + (m - i)) := by
      rw [← hskip, hfull, hr, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hpos heq

-- Divisibility of subProdSkip / riseProdSkip by factSkip2 and by p

theorem factSkip2_dvd_subProdSkip {M i p m : Nat}
    (hdiv : ∀ j, 1 ≤ j → j ≤ m → j ≠ p → j ∣ M) :
    factSkip2 i p m ∣ subProdSkip M i m := by
  induction m with
  | zero => exact Nat.dvd_refl 1
  | succ m ih =>
    unfold factSkip2 subProdSkip
    apply Nat.mul_dvd_mul (ih (fun j h1 h2 h3 => hdiv j h1 (by omega) h3))
    by_cases h1 : m + 1 = i
    · simp [h1]
    · by_cases h2 : m + 1 = p
      · simp [h2]
      · simp only [h1, h2, or_self, ite_false]
        exact Nat.dvd_sub (hdiv (m + 1) (by omega) (Nat.le_refl _) h2) (Nat.dvd_refl (m + 1))

theorem factSkip2_dvd_riseProdSkip {M i p m : Nat}
    (hdiv : ∀ j, 1 ≤ j → j ≤ m → j ≠ p → j ∣ M) :
    factSkip2 i p m ∣ riseProdSkip M i m := by
  induction m with
  | zero => exact Nat.dvd_refl 1
  | succ m ih =>
    unfold factSkip2 riseProdSkip
    apply Nat.mul_dvd_mul (ih (fun j h1 h2 h3 => hdiv j h1 (by omega) h3))
    by_cases h1 : m + 1 = i
    · simp [h1]
    · by_cases h2 : m + 1 = p
      · simp [h2]
      · simp only [h1, h2, or_self, ite_false]
        exact Nat.dvd_add (hdiv (m + 1) (by omega) (Nat.le_refl _) h2) (Nat.dvd_refl (m + 1))

theorem fact_eq_factSkip2_mul {i p m : Nat} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    fact m = factSkip2 i p m * (if i = p then p else i * p) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold fact factSkip2
    by_cases heq : i = p
    · subst heq
      simp only [ite_true, or_self]
      by_cases hm : m + 1 = i
      · subst hm
        simp only [ite_true, Nat.mul_one]
        have hsame : ∀ t, t ≤ m → factSkip2 (m + 1) (m + 1) t = fact t := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            unfold factSkip2 fact
            have hne : t + 1 ≠ m + 1 := by omega
            simp only [hne, or_self, ite_false]
            rw [iht (by omega), Nat.mul_comm]
        rw [hsame m (Nat.le_refl m), Nat.mul_comm]
      · simp only [hm, ite_false]
        have hih := ih (by omega) (by omega)
        simp only [ite_true] at hih
        rw [hih, Nat.mul_right_comm, Nat.mul_comm (m + 1)]
    · simp only [heq, ite_false]
      by_cases hmi : m + 1 = i
      · subst hmi
        simp only [true_or, ite_true, Nat.mul_one]
        have hsub : ∀ t, p ≤ t → t ≤ m → fact t = factSkip2 (m + 1) p t * p := by
          intro t hpt htm
          induction t with
          | zero => omega
          | succ t iht =>
            unfold fact factSkip2
            have hne1 : t + 1 ≠ m + 1 := by omega
            by_cases htp : t + 1 = p
            · subst htp
              simp only [or_true, ite_true, Nat.mul_one]
              have hsame : ∀ s, s ≤ t → factSkip2 (m + 1) (t + 1) s = fact s := by
                intro s hs
                induction s with
                | zero => rfl
                | succ s ihs =>
                  unfold factSkip2 fact
                  have ha : s + 1 ≠ m + 1 := by omega
                  have hb : s + 1 ≠ t + 1 := by omega
                  simp only [ha, hb, or_self, ite_false]
                  rw [ihs (by omega), Nat.mul_comm]
              rw [hsame t (Nat.le_refl t), Nat.mul_comm]
            · simp only [hne1, htp, or_self, ite_false]
              rw [iht (by omega) (by omega), Nat.mul_right_comm, Nat.mul_comm (t + 1)]
        rw [hsub m (by omega) (Nat.le_refl m), Nat.mul_left_comm]
      · by_cases hmp : m + 1 = p
        · subst hmp
          simp only [or_true, ite_true, Nat.mul_one]
          have hsub : ∀ t, i ≤ t → t ≤ m → fact t = factSkip2 i (m + 1) t * i := by
            intro t hit htm
            induction t with
            | zero => omega
            | succ t iht =>
              unfold fact factSkip2
              have hne2 : t + 1 ≠ m + 1 := by omega
              by_cases hti : t + 1 = i
              · subst hti
                simp only [true_or, ite_true, Nat.mul_one]
                have hsame : ∀ s, s ≤ t → factSkip2 (t + 1) (m + 1) s = fact s := by
                  intro s hs
                  induction s with
                  | zero => rfl
                  | succ s ihs =>
                    unfold factSkip2 fact
                    have ha : s + 1 ≠ t + 1 := by omega
                    have hb : s + 1 ≠ m + 1 := by omega
                    simp only [ha, hb, or_self, ite_false]
                    rw [ihs (by omega), Nat.mul_comm]
                rw [hsame t (Nat.le_refl t), Nat.mul_comm]
              · simp only [hti, hne2, or_self, ite_false]
                rw [iht (by omega) (by omega), Nat.mul_right_comm, Nat.mul_comm (t + 1)]
          rw [hsub m (by omega) (Nat.le_refl m), Nat.mul_left_comm, Nat.mul_comm (m + 1) i]
        · simp only [hmi, hmp, or_self, ite_false]
          have hih := ih (by omega) (by omega)
          simp only [heq, ite_false] at hih
          rw [hih, Nat.mul_right_comm, Nat.mul_comm (m + 1)]

theorem coprime_prime_factSkip2 {i p m : Nat} (hp : IsPrime p) (hlt : m < 2 * p) :
    Nat.Coprime p (factSkip2 i p m) := by
  induction m with
  | zero => exact Nat.coprime_one_right p
  | succ m ih =>
    unfold factSkip2
    apply Nat.Coprime.mul_right (ih (by omega))
    by_cases h : m + 1 = i ∨ m + 1 = p
    · simp only [h, ite_true]; exact Nat.coprime_one_right p
    · simp only [h, ite_false]
      apply prime_coprime_of_not_dvd hp
      intro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc
      have hne : m + 1 ≠ p := fun heq => h (Or.inr heq)
      have hc2 : 2 ≤ c := by
        by_cases hc1 : c = 1
        · subst hc1; simp at hc; exact absurd hc hne
        · omega
      have : 2 * p ≤ p * c := by rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_right p hc2
      omega

theorem dvd_subProdSkip_of_mem {M i m j p : Nat} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hne : j ≠ i) (hdvd : p ∣ M - j) : p ∣ subProdSkip M i m := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold subProdSkip
    by_cases hEq : m + 1 = j
    · subst hEq; simp only [hne, ite_false]; exact Nat.dvd_mul_left_of_dvd hdvd _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem dvd_riseProdSkip_of_mem {M i m j p : Nat} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hne : j ≠ i) (hdvd : p ∣ M + j) : p ∣ riseProdSkip M i m := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold riseProdSkip
    by_cases hEq : m + 1 = j
    · subst hEq; simp only [hne, ite_false]; exact Nat.dvd_mul_left_of_dvd hdvd _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

-- Simple q-adic valuation for proving non-divisibility at i0

def vp (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if hq : 2 ≤ q ∧ (n + 1) % q = 0 then
      have : (n + 1) / q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by have := hq.1; omega)
      1 + vp q ((n + 1) / q)
    else 0

theorem pow_dvd_of_le_vp {q n e : Nat} (hq : 2 ≤ q) (hn : 0 < n) (h : e ≤ vp q n) :
    q ^ e ∣ n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    cases n with
    | zero => omega
    | succ n' =>
      unfold vp at h
      by_cases hd : 2 ≤ q ∧ (n' + 1) % q = 0
      · simp only [hd.1, hd.2, and_self, dite_true] at h
        have hq_dvd : q ∣ n' + 1 := Nat.dvd_of_mod_eq_zero hd.2
        have hdiv_pos : 0 < (n' + 1) / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n') hq_dvd) (by omega)
        have hrec := ih hdiv_pos (by omega)
        have hmul : q * q ^ e ∣ q * ((n' + 1) / q) := Nat.mul_dvd_mul_left q hrec
        rw [Nat.mul_div_cancel' hq_dvd, Nat.mul_comm q (q ^ e), ← Nat.pow_succ] at hmul
        exact hmul
      · simp only [hd, dite_false] at h; omega

theorem le_vp_of_pow_dvd {q n e : Nat} (hq : 2 ≤ q) (hn : 0 < n) (h : q ^ e ∣ n) :
    e ≤ vp q n := by
  induction e generalizing n with
  | zero => exact Nat.zero_le _
  | succ e ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hq_dvd : q ∣ n' + 1 := Nat.dvd_trans ⟨q ^ e, by rw [Nat.pow_succ, Nat.mul_comm]⟩ h
      have hmod : (n' + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
      have hdiv_pos : 0 < (n' + 1) / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n') hq_dvd) (by omega)
      have hpow_div : q ^ e ∣ (n' + 1) / q := by
        obtain ⟨t, ht⟩ := h
        refine ⟨t, ?_⟩
        have hq0 : 0 < q := by omega
        have : q * ((n' + 1) / q) = q * (q ^ e * t) := by
          rw [Nat.mul_div_cancel' hq_dvd, ht, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (q ^ e) q t]
        exact Nat.eq_of_mul_eq_mul_left hq0 this
      have hrec := ih hdiv_pos hpow_div
      unfold vp
      simp only [hq, hmod, and_self, dite_true]
      omega

theorem vp_le_of_dvd {q a b : Nat} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
    vp q a ≤ vp q b :=
  le_vp_of_pow_dvd hq hb (Nat.dvd_trans (pow_dvd_of_le_vp hq ha (Nat.le_refl _)) h)

theorem vp_mul {q a b : Nat} (hq : IsPrime q) (ha : 0 < a) (hb : 0 < b) :
    vp q (a * b) = vp q a + vp q b := by
  have hq2 := hq.1
  have hge : vp q a + vp q b ≤ vp q (a * b) := by
    apply le_vp_of_pow_dvd hq2 (Nat.mul_pos ha hb)
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (pow_dvd_of_le_vp hq2 ha (Nat.le_refl _))
      (pow_dvd_of_le_vp hq2 hb (Nat.le_refl _))
  have hle : vp q (a * b) ≤ vp q a + vp q b := Classical.byContradiction fun hgt => by
    have hpow : q ^ (vp q a + vp q b + 1) ∣ a * b :=
      pow_dvd_of_le_vp hq2 (Nat.mul_pos ha hb) (by omega)
    obtain ⟨a', ha'⟩ := pow_dvd_of_le_vp hq2 ha (Nat.le_refl (vp q a))
    obtain ⟨b', hb'⟩ := pow_dvd_of_le_vp hq2 hb (Nat.le_refl (vp q b))
    have hna' : ¬ q ∣ a' := by
      intro ⟨c, hc⟩
      have hpa : q ^ (vp q a + 1) ∣ a := ⟨c, by
        calc a = q ^ vp q a * a' := ha'
          _ = q ^ vp q a * (q * c) := by rw [hc]
          _ = q ^ (vp q a + 1) * c := by rw [Nat.pow_succ, Nat.mul_assoc]⟩
      have := le_vp_of_pow_dvd hq2 ha hpa; omega
    have hnb' : ¬ q ∣ b' := by
      intro ⟨c, hc⟩
      have hpb : q ^ (vp q b + 1) ∣ b := ⟨c, by
        calc b = q ^ vp q b * b' := hb'
          _ = q ^ vp q b * (q * c) := by rw [hc]
          _ = q ^ (vp q b + 1) * c := by rw [Nat.pow_succ, Nat.mul_assoc]⟩
      have := le_vp_of_pow_dvd hq2 hb hpb; omega
    have hq_pos : 0 < q ^ (vp q a + vp q b) := Nat.pow_pos (by omega)
    have hq_ab' : q ∣ a' * b' := by
      obtain ⟨t, ht⟩ := hpow
      refine ⟨t, ?_⟩
      have : q ^ (vp q a + vp q b) * (a' * b') = q ^ (vp q a + vp q b) * (q * t) := by
        calc q ^ (vp q a + vp q b) * (a' * b')
            = (q ^ vp q a * a') * (q ^ vp q b * b') := by
              rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (q ^ vp q b) a' b', ← Nat.mul_assoc]
          _ = a * b := by rw [← ha', ← hb']
          _ = q ^ (vp q a + vp q b + 1) * t := ht
          _ = q ^ (vp q a + vp q b) * (q * t) := by rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hq_pos this
    rcases prime_dvd_mul hq hq_ab' with h1 | h2
    · exact hna' h1
    · exact hnb' h2
  omega

theorem vp_sub_eq_of_lt {q M j : Nat} (hq : 2 ≤ q) (hj : 0 < j) (hjm : j < M)
    (hlt : vp q j < vp q M) : vp q (M - j) = vp q j := by
  have hge : vp q j ≤ vp q (M - j) := by
    apply le_vp_of_pow_dvd hq (by omega)
    exact Nat.dvd_sub (pow_dvd_of_le_vp hq (by omega) (by omega))
      (pow_dvd_of_le_vp hq hj (Nat.le_refl _))
  have hle : vp q (M - j) ≤ vp q j := Classical.byContradiction fun hgt => by
    have h1 : q ^ (vp q j + 1) ∣ M - j := pow_dvd_of_le_vp hq (by omega) (by omega)
    have h2 : q ^ (vp q j + 1) ∣ M := pow_dvd_of_le_vp hq (by omega) (by omega)
    have h3 : q ^ (vp q j + 1) ∣ M - (M - j) := Nat.dvd_sub h2 h1
    have h4 : M - (M - j) = j := by omega
    rw [h4] at h3
    have := le_vp_of_pow_dvd hq hj h3
    omega
  omega

theorem vp_add_eq_of_lt {q M j : Nat} (hq : 2 ≤ q) (hj : 0 < j) (hM : 0 < M)
    (hlt : vp q j < vp q M) : vp q (M + j) = vp q j := by
  have hge : vp q j ≤ vp q (M + j) := by
    apply le_vp_of_pow_dvd hq (by omega)
    exact Nat.dvd_add (pow_dvd_of_le_vp hq hM (by omega))
      (pow_dvd_of_le_vp hq hj (Nat.le_refl _))
  have hle : vp q (M + j) ≤ vp q j := Classical.byContradiction fun hgt => by
    have h1 : q ^ (vp q j + 1) ∣ M + j := pow_dvd_of_le_vp hq (by omega) (by omega)
    have h2 : q ^ (vp q j + 1) ∣ M := pow_dvd_of_le_vp hq hM (by omega)
    have h3 : q ^ (vp q j + 1) ∣ (M + j) - M := Nat.dvd_sub h1 h2
    have h4 : (M + j) - M = j := by omega
    rw [h4] at h3
    have := le_vp_of_pow_dvd hq hj h3
    omega
  omega

theorem vp_subProdSkip_zero {q M m : Nat} (hq : IsPrime q) (hMm : m < M)
    (hlt : ∀ j, 1 ≤ j → j ≤ m → vp q j < vp q M) :
    vp q (subProdSkip M 0 m) = vp q (fact m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold subProdSkip fact
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ite_false]
    have hpos1 : 0 < subProdSkip M 0 m := by
      clear ih hlt hne
      induction m with
      | zero => simp [subProdSkip]
      | succ r ihr =>
        unfold subProdSkip
        have hr : r + 1 ≠ 0 := by omega
        simp only [hr, ite_false]
        exact Nat.mul_pos (ihr (by omega)) (by omega)
    rw [vp_mul hq hpos1 (by omega), vp_mul hq (Nat.succ_pos m) (fact_pos m),
        ih (by omega) (fun j h1 h2 => hlt j h1 (by omega)),
        vp_sub_eq_of_lt hq.1 (Nat.succ_pos m) hMm (hlt (m + 1) (by omega) (Nat.le_refl _)),
        Nat.add_comm]

theorem vp_riseProdSkip_zero {q M m : Nat} (hq : IsPrime q) (hM : 0 < M)
    (hlt : ∀ j, 1 ≤ j → j ≤ m → vp q j < vp q M) :
    vp q (riseProdSkip M 0 m) = vp q (fact m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold riseProdSkip fact
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ite_false]
    have hpos1 : 0 < riseProdSkip M 0 m := by
      clear ih hlt hne
      induction m with
      | zero => simp [riseProdSkip]
      | succ r ihr =>
        unfold riseProdSkip
        have hr : r + 1 ≠ 0 := by omega
        simp only [hr, ite_false]
        exact Nat.mul_pos ihr (by omega)
    rw [vp_mul hq hpos1 (by omega), vp_mul hq (Nat.succ_pos m) (fact_pos m),
        ih (fun j h1 h2 => hlt j h1 (by omega)),
        vp_add_eq_of_lt hq.1 (Nat.succ_pos m) hM (hlt (m + 1) (by omega) (Nat.le_refl _)),
        Nat.add_comm]

-- Main Theorem for Erdős Problem #1063!

/--
**Erdős Problem #1063 Upper Bound (`erdos_1063_of_prime_in_interval`):**
For every `k ≥ 6` and every prime `p` with `k / 2 < p ≤ 2 * (k - 1) / 3`, there exists
`n` with `2 * k ≤ n < 2 * lcm(1, ..., k - 1) + k` such that all but one of
`n, n - 1, ..., n - (k - 1)` divide `choose n k`.
-/
theorem erdos_1063_of_prime_in_interval {k p : Nat}
    (hk : 6 ≤ k) (hp : IsPrime p) (hlo : k < 2 * p) (hhi : 3 * p ≤ 2 * (k - 1)) :
    ∃ n i0 : Nat,
      2 * k ≤ n ∧
      n < 2 * lcmUpto (k - 1) + k ∧
      i0 < k ∧
      ¬ ((n - i0) ∣ choose n k) ∧
      ∀ i : Nat, i < k → i ≠ i0 → (n - i) ∣ choose n k := by
  let L := lcmUpto (k - 1)
  have hL_pos : 0 < L := lcmUpto_pos (k - 1)
  have hp_ge2 : 2 ≤ p := hp.1
  have hp_le_km1 : p ≤ k - 1 := by omega
  have hp_dvd_L : p ∣ L := dvd_lcmUpto (by omega) hp_le_km1
  have hp_dvd_kL : p ∣ k * L := Nat.dvd_mul_left_of_dvd hp_dvd_L k
  let M := (k * L) / p
  have hpM : p * M = k * L := Nat.mul_div_cancel' hp_dvd_kL
  have hM_lt_2L : M < 2 * L := by
    have : p * M < p * (2 * L) := by
      rw [hpM]
      calc k * L < (2 * p) * L := Nat.mul_lt_mul_of_pos_right hlo hL_pos
        _ = p * (2 * L) := by rw [Nat.mul_comm 2 p, Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_left this
  have hL_ge_2k : 2 * k ≤ M := by
    -- Since p ≤ k - 1, M = k * (L / p) ≥ k * 2 because 2 ∣ L and p > 2 so 2 ∣ L / p!
    have hp_gt2 : 2 < p := by omega
    have h2_dvd_L : 2 ∣ L := dvd_lcmUpto (by omega) (by omega)
    have hcop_2p : Nat.Coprime p 2 := prime_coprime_of_not_dvd hp (by intro hd; have := Nat.le_of_dvd (by decide) hd; omega)
    obtain ⟨L', hL'⟩ := hp_dvd_L
    have h2_dvd_L' : 2 ∣ L' := hcop_2p.symm.dvd_of_dvd_mul_left (hL' ▸ h2_dvd_L)
    have hL'_pos : 0 < L' := Classical.byContradiction fun h0 => by
      have : L' = 0 := by omega
      rw [this, Nat.mul_zero] at hL'
      omega
    have hL'_ge2 : 2 ≤ L' := Nat.le_of_dvd hL'_pos h2_dvd_L'
    have hM_eq : M = k * L' := by
      have : p * M = p * (k * L') := by rw [hpM, hL', Nat.mul_left_comm]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [hM_eq]
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * L' := Nat.mul_le_mul_left k hL'_ge2
  -- Show p ∤ M: since p ∤ k and p^2 ∤ L
  have hp_not_dvd_k : ¬ p ∣ k := by
    intro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
    have hc1 : c ≠ 1 := by intro h1; subst h1; simp at hc; omega
    have : 2 * p ≤ p * c := by rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_right p (by omega)
    omega
  have hp_sq_not_L : ¬ (p * p ∣ L) := by
    apply prime_sq_not_dvd_lcmUpto hp
    have : 4 ≤ p := by omega
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hp_not_dvd_M : ¬ p ∣ M := by
    intro ⟨c, hc⟩
    have h1 : p * p ∣ k * L := ⟨c, by rw [← hpM, hc, ← Nat.mul_assoc]⟩
    have hcop : Nat.Coprime (p * p) k :=
      (prime_coprime_of_not_dvd hp hp_not_dvd_k).mul_left (prime_coprime_of_not_dvd hp hp_not_dvd_k)
    exact hp_sq_not_L (hcop.dvd_of_dvd_mul_left h1)
  -- Helper: for every j in 1..k-1 with j ≠ p, j ∣ M AND k * j ∣ M!
  have hkj_dvd_M : ∀ j, 1 ≤ j → j ≤ k - 1 → j ≠ p → k * j ∣ M := by
    intro j hj1 hjm hjp
    have hjL : j ∣ L := dvd_lcmUpto hj1 hjm
    have hkj : k * j ∣ p * M := by rw [hpM]; exact Nat.mul_dvd_mul_left k hjL
    have hcop_j : Nat.Coprime p j := by
      apply prime_coprime_of_not_dvd hp
      intro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
      have hc1 : c ≠ 1 := by intro h1; subst h1; simp at hc; exact hjp hc
      have : 2 * p ≤ p * c := by rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_right p (by omega)
      omega
    have hcop_kj : Nat.Coprime p (k * j) :=
      (prime_coprime_of_not_dvd hp hp_not_dvd_k).mul_right hcop_j
    exact hcop_kj.symm.dvd_of_dvd_mul_left hkj
  have hk_dvd_M : k ∣ M := by
    have h1 := hkj_dvd_M 1 (by omega) (by omega) (by omega)
    simpa using h1
  have hj_dvd_M : ∀ j, 1 ≤ j → j ≤ k - 1 → j ≠ p → j ∣ M := fun j h1 h2 h3 =>
    Nat.dvd_trans (Nat.dvd_mul_left j k) (hkj_dvd_M j h1 h2 h3)
  -- Pick a prime q ∣ k (so q ≠ p) for proving non-divisibility at i0
  obtain ⟨q, hqp, hqk⟩ := exists_prime_dvd (by omega : 2 ≤ k)
  have hq_ne_p : q ≠ p := fun heq => hp_not_dvd_k (heq ▸ hqk)
  have hvp_lt : ∀ j, 1 ≤ j → j ≤ k - 1 → vp q j < vp q M := by
    intro j hj1 hjm
    have hjL : j ∣ L := dvd_lcmUpto hj1 hjm
    have hv_jL : vp q j ≤ vp q L := vp_le_of_dvd hqp.1 (by omega) hL_pos hjL
    have hv_k : 1 ≤ vp q k := le_vp_of_pow_dvd hqp.1 (by omega) (by simpa using hqk)
    have hv_p : vp q p = 0 := Classical.byContradiction fun hnz => by
      have hqp_dvd : q ∣ p := by simpa using pow_dvd_of_le_vp hqp.1 (by omega) (by omega : 1 ≤ vp q p)
      rcases hp.2 q hqp_dvd with h1 | h2
      · have := hqp.1; omega
      · exact hq_ne_p h2
    have hv_eq : vp q (p * M) = vp q (k * L) := congrArg (vp q) hpM
    rw [vp_mul hqp (by omega) (by omega), vp_mul hqp (by omega) hL_pos, hv_p, Nat.zero_add] at hv_eq
    omega
  -- Split on r = M % p ∈ [1, p - 1]
  let r := M % p
  have hr_def : r = M % p := rfl
  have hr_pos : 1 ≤ r := Classical.byContradiction fun h0 => by
    have : M % p = 0 := by omega
    exact hp_not_dvd_M (Nat.dvd_of_mod_eq_zero this)
  have hr_lt : r < p := Nat.mod_lt M (by omega)
  have hkm1 : k - 1 + 1 = k := by omega
  by_cases hcase : r ≤ (p - 1) / 2
  · -- CASE 1: n = M, i0 = 0
    refine ⟨M, 0, hL_ge_2k, by omega, by omega, ?_, ?_⟩
    · -- Non-divisibility at i0 = 0
      rw [dvd_choose_iff (by omega) (by omega), ← hkm1, fallProdSkip_zero_eq_subProdSkip]
      intro hdvd
      have hpos_sub : 0 < subProdSkip M 0 (k - 1) := by
        have hrec : ∀ m, m < M → 0 < subProdSkip M 0 m := by
          intro m hm
          induction m with
          | zero => simp [subProdSkip]
          | succ m ihm =>
            unfold subProdSkip
            have hne : m + 1 ≠ 0 := by omega
            simp only [hne, ite_false]
            exact Nat.mul_pos (ihm (by omega)) (by omega)
        exact hrec (k - 1) (by omega)
      have hle := vp_le_of_dvd hqp.1 (fact_pos (k - 1 + 1)) hpos_sub hdvd
      rw [vp_subProdSkip_zero hqp (by omega) hvp_lt] at hle
      have hfact_step : fact (k - 1 + 1) = k * fact (k - 1) := by rw [fact, hkm1]
      rw [hfact_step, vp_mul hqp (by omega) (fact_pos (k - 1))] at hle
      have hv_k : 1 ≤ vp q k := le_vp_of_pow_dvd hqp.1 (by omega) (by simpa using hqk)
      omega
    · -- Divisibility for all 1 ≤ i < k
      intro i hik hi0
      rw [dvd_choose_iff hik (by omega), ← hkm1, fallProdSkip_eq_M_mul_subProdSkip M i (k - 1) (by omega)]
      -- Split fact k = p * (k * factSkip2 i p (k - 1) * (if i = p then 1 else i))
      have hfk : fact (k - 1 + 1) = p * (factSkip2 i p (k - 1) * (k * (if i = p then 1 else i))) := by
        have hstep : fact (k - 1 + 1) = k * fact (k - 1) := by rw [fact, hkm1]
        rw [hstep, fact_eq_factSkip2_mul (i := i) (p := p) (m := k - 1) (by omega) (by omega) (by omega) hp_le_km1]
        by_cases hip : i = p
        · simp only [hip, ite_true, Nat.mul_one]
          rw [Nat.mul_left_comm k (factSkip2 p p (k - 1)) p, Nat.mul_comm k p, Nat.mul_left_comm]
        · simp only [hip, ite_false]
          rw [Nat.mul_comm i p, ← Nat.mul_assoc (factSkip2 i p (k - 1)) p i,
              Nat.mul_left_comm k (factSkip2 i p (k - 1) * p) i,
              Nat.mul_comm (factSkip2 i p (k - 1)) p,
              Nat.mul_assoc]
      rw [hfk]
      have hcop_rest : Nat.Coprime p (factSkip2 i p (k - 1) * (k * (if i = p then 1 else i))) := by
        apply Nat.Coprime.mul_right (coprime_prime_factSkip2 hp (by omega))
        apply Nat.Coprime.mul_right (prime_coprime_of_not_dvd hp hp_not_dvd_k)
        by_cases hip : i = p
        · simp only [hip, ite_true]; exact Nat.coprime_one_right p
        · simp only [hip, ite_false]
          apply prime_coprime_of_not_dvd hp
          intro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
          have hc1 : c ≠ 1 := by intro h1; subst h1; simp at hc; exact hip hc
          have : 2 * p ≤ p * c := by rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_right p (by omega)
          omega
      apply hcop_rest.mul_dvd_of_dvd_of_dvd
      · -- p ∣ M * subProdSkip M i (k - 1): pick j = r or j = r + p (whichever ≠ i)
        apply Nat.dvd_mul_left_of_dvd
        have hp_Mr : p ∣ M - r := ⟨M / p, by have hdm := Nat.div_add_mod M p; omega⟩
        by_cases hir : r ≠ i
        · exact dvd_subProdSkip_of_mem hr_pos (by omega) hir hp_Mr
        · have hirp : r + p ≠ i := by omega
          apply dvd_subProdSkip_of_mem (by omega) (by omega) hirp
          have hsub_eq : M - (r + p) = (M - r) - p := by omega
          rw [hsub_eq]
          exact Nat.dvd_sub hp_Mr (Nat.dvd_refl p)
      · -- factSkip2 i p (k - 1) * (k * (if i = p then 1 else i)) ∣ M * subProdSkip M i (k - 1)
        rw [Nat.mul_comm M (subProdSkip M i (k - 1))]
        apply Nat.mul_dvd_mul (factSkip2_dvd_subProdSkip hj_dvd_M)
        by_cases hip : i = p
        · simp only [hip, ite_true, Nat.mul_one]; exact hk_dvd_M
        · simp only [hip, ite_false]; exact hkj_dvd_M i (by omega) (by omega) hip
  · -- CASE 2: n = M + (k - 1), i0 = k - 1
    refine ⟨M + (k - 1), k - 1, by omega, by omega, by omega, ?_, ?_⟩
    · -- Non-divisibility at i0 = k - 1
      rw [dvd_choose_iff (by omega) (by omega)]
      have hfp : fallProdSkip (M + (k - 1)) (k - 1) k = riseProdSkip M 0 (k - 1) := by
        have h1 : fallProdSkip (M + (k - 1)) (k - 1) k = fallProdSkip (M + (k - 1)) (k - 1) (k - 1 + 1) :=
          congrArg (fallProdSkip (M + (k - 1)) (k - 1)) hkm1.symm
        rw [h1, fallProdSkip_add_eq_riseProdSkip (by omega) (Nat.le_refl (k - 1))]
        simp only [ite_true, Nat.sub_self, Nat.one_mul]
      rw [hfp]
      intro hdvd
      have hpos_rise : 0 < riseProdSkip M 0 (k - 1) := by
        have hrec : ∀ m, 0 < riseProdSkip M 0 m := by
          intro m
          induction m with
          | zero => simp [riseProdSkip]
          | succ m ihm =>
            unfold riseProdSkip
            have hne : m + 1 ≠ 0 := by omega
            simp only [hne, ite_false]
            exact Nat.mul_pos ihm (by omega)
        exact hrec (k - 1)
      have hle := vp_le_of_dvd hqp.1 (fact_pos k) hpos_rise hdvd
      rw [vp_riseProdSkip_zero hqp (by omega) hvp_lt] at hle
      have hfact_step : fact k = k * fact (k - 1) := by
        have h1 : fact k = fact (k - 1 + 1) := congrArg fact hkm1.symm
        rw [h1, fact, hkm1]
      rw [hfact_step, vp_mul hqp (by omega) (fact_pos (k - 1))] at hle
      have hv_k : 1 ≤ vp q k := le_vp_of_pow_dvd hqp.1 (by omega) (by simpa using hqk)
      omega
    · -- Divisibility for all i < k - 1
      intro i hik hikm1
      let d := (k - 1) - i
      have hd_def : d = (k - 1) - i := rfl
      have hd1 : 1 ≤ d := by omega
      have hdm : d ≤ k - 1 := by omega
      rw [dvd_choose_iff hik (by omega)]
      have hfp : fallProdSkip (M + (k - 1)) i k = M * riseProdSkip M d (k - 1) := by
        have h1 : fallProdSkip (M + (k - 1)) i k = fallProdSkip (M + (k - 1)) i (k - 1 + 1) :=
          congrArg (fallProdSkip (M + (k - 1)) i) hkm1.symm
        rw [h1, fallProdSkip_add_eq_riseProdSkip (by omega) (by omega)]
        simp only [hikm1, ite_false, ← hd_def]
      rw [hfp]
      have hfk : fact k = p * (factSkip2 d p (k - 1) * (k * (if d = p then 1 else d))) := by
        have hstep : fact k = k * fact (k - 1) := by
          have h1 : fact k = fact (k - 1 + 1) := congrArg fact hkm1.symm
          rw [h1, fact, hkm1]
        rw [hstep, fact_eq_factSkip2_mul (i := d) (p := p) (m := k - 1) hd1 hdm (by omega) hp_le_km1]
        by_cases hdp : d = p
        · simp only [hdp, ite_true, Nat.mul_one]
          rw [Nat.mul_left_comm k (factSkip2 p p (k - 1)) p, Nat.mul_comm k p, Nat.mul_left_comm]
        · simp only [hdp, ite_false]
          rw [Nat.mul_comm d p, ← Nat.mul_assoc (factSkip2 d p (k - 1)) p d,
              Nat.mul_left_comm k (factSkip2 d p (k - 1) * p) d,
              Nat.mul_comm (factSkip2 d p (k - 1)) p,
              Nat.mul_assoc]
      rw [hfk]
      have hcop_rest : Nat.Coprime p (factSkip2 d p (k - 1) * (k * (if d = p then 1 else d))) := by
        apply Nat.Coprime.mul_right (coprime_prime_factSkip2 hp (by omega))
        apply Nat.Coprime.mul_right (prime_coprime_of_not_dvd hp hp_not_dvd_k)
        by_cases hdp : d = p
        · simp only [hdp, ite_true]; exact Nat.coprime_one_right p
        · simp only [hdp, ite_false]
          apply prime_coprime_of_not_dvd hp
          intro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
          have hc1 : c ≠ 1 := by intro h1; subst h1; simp at hc; exact hdp hc
          have : 2 * p ≤ p * c := by rw [Nat.mul_comm p c]; exact Nat.mul_le_mul_right p (by omega)
          omega
      apply hcop_rest.mul_dvd_of_dvd_of_dvd
      · -- p ∣ M * riseProdSkip M d (k - 1): pick s = p - r or s + p (whichever ≠ d)
        apply Nat.dvd_mul_left_of_dvd
        let s := p - r
        have hs1 : 1 ≤ s := by omega
        have hsp_le : s + p ≤ k - 1 := by omega
        have hp_Ms : p ∣ M + s := by
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod, ← hr_def]
          have : r + s = p := by omega
          rw [Nat.mod_eq_of_lt (by omega : s < p), this, Nat.mod_self]
        have hp_Msp : p ∣ M + (s + p) := by
          rw [← Nat.add_assoc]; exact Nat.dvd_add hp_Ms (Nat.dvd_refl p)
        by_cases hsd : s ≠ d
        · exact dvd_riseProdSkip_of_mem hs1 (by omega) hsd hp_Ms
        · exact dvd_riseProdSkip_of_mem (by omega) hsp_le (by omega) hp_Msp
      · rw [Nat.mul_comm M (riseProdSkip M d (k - 1))]
        apply Nat.mul_dvd_mul (factSkip2_dvd_riseProdSkip hj_dvd_M)
        by_cases hdp : d = p
        · simp only [hdp, ite_true, Nat.mul_one]; exact hk_dvd_M
        · simp only [hdp, ite_false]; exact hkj_dvd_M d hd1 hdm hdp

#print axioms erdos_1063_of_prime_in_interval

end Erdos1063UpperBound
