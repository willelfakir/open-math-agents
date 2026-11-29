import Std

/-!
Erdős 1052, desk notes 320842 and 320854.

In the exactly-four-extra branch, |S|<=110 and a=v2(n)<=154*2^110 (<2^118). Thus any countersequence with a above this explicit cutoff must have at least five extra simple primes. The whole unrestricted upper bound remains open. Uses #288033, #288447, #297138, #297491.

Write m=|S|, and h=sum_{S}1/z. The admissibility cap gives h<=4/[2097(m+3)] by first-order expansion. Suppose m>=111. If two distinct repeated primes divide the shifted extras, they belong to different shifts (each shift <=1815397 and two repeated primes already multiply to >=25000^2). Choose distinct such shifts. Their two repeated primes cost at least 2/(q3+1)+2/(q4+1) in h for q1<q2<q3<q4. Put U as in the certificate below. By the unitary product and #288033, 2<=U*(1+1/q3)*(1+1/q4). The union bound applied to the two inverse factors gives 1-U/2<=1/(q3+1)+1/(q4+1), contradicting distinctShifts.

Otherwise use the three remaining rows in #297491. The forced z has exponent >=3 and a>=64. After removing z the other repeated primes cost at most r=h_bound-1/z in reciprocal sum, where h_bound=4/(2097*114). If r<0 immediate contradiction; else their power reciprocals sum to at most r^2, so their product of abundance factors is at most 1/(1-r^2). The certificate 'rows' rules out all three.

Let D be the product of the fourteen simple odd primes, A the product of their shifts, and sort the remaining prime powers into xs, including 2^a. Then |xs|<=111, 222D<=2^154 (#288447), and A*prod(x+1)=2D*prod(x). The appended code gives a Lean-checked generic lemma bounding every x by 2^(154*2^(|xs|-1)); specialize to 2^a. The original problem-to-list transfer uses the above written argument and earlier case analysis; this is not a checker submission.
-/

namespace Four
def ab (t : Nat) : Rat := 1+1/(t : Rat)
def fixed : Rat := 2^48/140740892133313
def gap (qs : List Nat) : Rat := 2 / qs.foldl (fun a q => a*ab q) fixed
def h : Rat := 4/(2097*114)
def u : Rat := fixed*ab (2^48)*ab 625000000*(ab 126943)^2
theorem distinctShifts : h < 2*(1-u/2) := by decide +kernel
def small (qs : List Nat) (z : Nat) : Prop :=
  let r := h-1/(z:Rat)
  r < 0 ∨ ab (2^64)*ab (z^3) < gap qs * (1-r*r)
instance (qs : List Nat) (z : Nat) : Decidable (small qs z) := by unfold small; infer_instance
theorem rows : small [126943,131071,205651,262111] 51413 ∧
    small [126943,131071,205657,262111] 102829 ∧ small [131071,155383,158617,262111] 79309 := by decide +kernel
theorem prefixBound : 222 * ([3,5,7,19,31,223,607,3967,8191,19423,165402,183982,237293,1815396] : List Nat).prod ≤ 2^154 := by decide +kernel
#print axioms distinctShifts
#print axioms rows
#print axioms prefixBound
end Four

namespace Tail
def bot (xs : List Nat) := xs.prod
def top (xs : List Nat) := (xs.map (·+1)).prod
theorem loss (t : Nat) (xs : List Nat) (hl : ∀ x ∈ xs, t ≤ x) :
    (t+1)*top xs ≤ (t+1)*bot xs + xs.length*top xs := by
  induction xs with
  | nil => simp [bot,top]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have ih' := ih (fun z hz => hl z (by simp [hz]))
    have h1 := Nat.mul_le_mul_left x ih'
    have h2 := Nat.mul_le_mul_right (top xs) (Nat.succ_le_succ hx)
    simp only [List.length_cons]
    change (t+1)*((x+1)*top xs) ≤ (t+1)*(x*bot xs)+(xs.length+1)*((x+1)*top xs)
    grind
theorem next_le {A D t : Nat} {xs : List Nat} (lt : A < 2*D)
    (eq : A*top xs = 2*D*bot xs) (pos : 0 < top xs)
    (hl : ∀ x ∈ xs, t ≤ x) : t+1 ≤ 2*D*xs.length := by
  have h := Nat.mul_le_mul_left (2*D) (loss t xs hl)
  have hlt := Nat.mul_le_mul_right ((t+1)*top xs) (Nat.succ_le_of_lt lt)
  have he := congrArg ((t+1)*·) eq
  apply Nat.le_of_mul_le_mul_right _ pos
  grind
theorem top_pos (xs : List Nat) : 0 < top xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos _) ih
theorem bot_lt {t : Nat} {ts : List Nat} (hp : ∀ x ∈ t::ts, 0 < x) :
    bot (t::ts) < top (t::ts) := by
  induction ts generalizing t with
  | nil => simp [bot,top]
  | cons y ys ih =>
    have hh := ih (t := y) (fun x hx => hp x (by simp [hx]))
    change t * bot (y::ys) < (t+1) * top (y::ys)
    have hh' := Nat.mul_le_mul_left t (Nat.le_of_lt hh)
    have hz := top_pos (y::ys)
    grind
theorem bound {xs : List Nat} {A D C b : Nat} (sorted : xs.Pairwise (· ≤ ·))
    (hp : ∀ x ∈ xs, 0 < x) (hd : 0 < D)
    (eq : A*top xs = 2*D*bot xs) (hc : 2*xs.length ≤ C)
    (h0 : C*D ≤ 2^b) {q : Nat} (hq : q ∈ xs) :
    q ≤ 2^(b*2^(xs.length-1)) := by
  induction xs generalizing A D b with
  | nil => simp at hq
  | cons t ts ih =>
    have ord := List.pairwise_cons.mp sorted
    have lt : A < 2*D := by
      have hlt := Nat.mul_lt_mul_of_pos_left (bot_lt hp) (by omega : 0 < 2*D)
      rw [←eq] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    have ht := next_le lt eq (top_pos _) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact Nat.le_refl _
      · exact ord.1 x hm)
    have hc' : 2*D*(t::ts).length ≤ C*D := by
      have := Nat.mul_le_mul_right D hc
      grind
    have hb := Nat.le_trans (Nat.le_trans ht hc') h0
    simp only [List.length_cons, Nat.add_sub_cancel] at *
    rcases List.mem_cons.mp hq with rfl | hmem
    · have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_right b (Nat.pow_pos (by decide : 0<2) (n := ts.length)))
      exact (by omega : q ≤ 2^b) |> fun hq' => Nat.le_trans hq' h
    · have hnew : C*(D*t) ≤ 2^(2*b) := by
        have hh := Nat.mul_le_mul h0 (Nat.le_of_succ_le hb)
        rw [Nat.mul_comm 2 b, Nat.pow_mul]
        grind
      have hnewEq : (A*(t+1))*top ts = 2*(D*t)*bot ts := by
        change A*((t+1)*top ts) = 2*D*(t*bot ts) at eq
        grind
      have h := ih ord.2 (fun x hx => hp x (by simp [hx]))
        (Nat.mul_pos hd (hp t (by simp))) hnewEq (by omega) hnew hmem
      have hlen : 0 < ts.length := List.length_pos_of_mem hmem
      have he : 2*b*2^(ts.length-1) = b*2^ts.length := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ts.length ≠ 0)
        rw [hk]; simp [Nat.pow_succ]; grind
      simpa [he] using h
#print axioms bound
end Tail
