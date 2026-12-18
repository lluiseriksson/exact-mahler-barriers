import Init

namespace Barriers

-- Integer coefficient identities can be checked in a common monomial order.
local macro "collectTerms" : tactic =>
  `(tactic| (simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
     Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.mul_one,
     Int.one_mul, Int.mul_zero, Int.zero_mul, Int.mul_assoc,
     Int.mul_comm, Int.mul_left_comm] <;> omega))

def U (y : Int) : Nat → Int
  | 0 => 1
  | 1 => y
  | n+2 => y * U y (n+1) - U y n

theorem endpoint (n : Nat) : U 2 n = (n : Int) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have h := ih n (by omega)
    have k := ih (n+1) (by omega)
    rw [U, k, h]; omega

theorem parity (y : Int) (n : Nat) : U (-y) n = (-1 : Int)^n * U y n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  match n with
  | 0 => simp [U]
  | 1 => simp [U]
  | n+2 =>
    have h := ih n (by omega)
    have k := ih (n+1) (by omega)
    rw [U, k, h, U.eq_3 y (n), Int.pow_succ (-1) (n+1), Int.pow_succ (-1) n]
    collectTerms

theorem continuantAdd (y : Int) (m n : Nat) :
    U y (m+n+2) = U y (m+1) * U y (n+1) - U y m * U y n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  match n with
  | 0 => rw [U.eq_3 y m, U.eq_2 y, U.eq_1 y]; collectTerms
  | 1 =>
    rw [U.eq_3 y (m+1), U.eq_3 y (m), U.eq_3 y 0, U.eq_2 y, U.eq_1 y]
    collectTerms
  | n+2 =>
    have h := ih n (by omega)
    have k := ih (n+1) (by omega)
    erw [U.eq_3 y (m+(n+2)), k, h, U.eq_3 y (n+1), U.eq_3 y (n)]
    collectTerms

def charge (y a : Int) (i j : Nat) : Int :=
  U y (i+j+1) - a * U y i * U y j

theorem chargeEndpoint (a : Int) (i j : Nat) :
    charge 2 a i j = (i : Int) + j + 2 - a * (i+1 : Int) * (j+1 : Int) := by
  unfold charge
  rw [endpoint, endpoint, endpoint]
  omega

theorem moveCharge (y a : Int) (i j : Nat) :
    charge y a i (i+j+2) - charge y a (i+1) (i+j+1) = a * U y j := by
  have det : U y (i+1) * U y (i+j+1) - U y i * U y (i+j+2) = U y j := by
    induction i with
    | zero =>
      rw [Nat.zero_add j, U.eq_3 y (j), U.eq_2 y, U.eq_1 y]
      collectTerms
    | succ i ih =>
      rw [← ih, show i+1+j = i+j+1 by omega, U.eq_3 y (i), U.eq_3 y (i+j+1), show i+j+1+1 = i+j+2 by omega]
      collectTerms
  unfold charge
  rw [← det, show i+1+(i+j+1)+1 = i+(i+j+2)+1 by omega]
  collectTerms

theorem exteriorGrowth (y : Int) (hy : 2 ≤ y) (n : Nat) :
    0 < U y n ∧ U y n < U y (n+1) := by
  induction n with
  | zero => rw [U, U]; omega
  | succ n ih =>
    rw [U.eq_3 y (n)]
    have := Int.mul_le_mul_of_nonneg_right hy (show 0 ≤ U y (n+1) by omega)
    omega

theorem sturmPivot (y t u v : Int) (hu : u = 0) (hv : v ≠ 0) :
    v * ((y-t)*u - v) < 0 := by
  rw [hu, Int.mul_zero, Int.zero_sub, Int.mul_neg]
  by_cases h : 0 < v
  · have := Int.mul_pos h h
    omega
  · have hh : 0 < -v := by omega
    have := Int.mul_pos hh hh
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
    omega

def defect (p : Nat → Int) (d k : Nat) := p k - p (d-k)

theorem mirrorDefect (p : Nat → Int) (d k : Nat) (hk : k ≤ d)
    (h : defect p d k ≠ 0) :
    d-k ≠ k ∧ defect p d (d-k) = -defect p d k ∧ defect p d (d-k) ≠ 0 := by
  unfold defect at *
  rw [Nat.sub_sub_self hk]
  constructor
  · intro he
    rw [he] at h
    omega
  · omega

theorem dualCancellation (b h c C l x f g F G : Int)
    (hl : l = h+h+c-2+b+b) (hf : f-g = c*x) (hF : F-G = c*g+C*x) :
    ((b+b+h*h)*x + (h+h)*f + F) +
    ((b+b+b+b-1-b*b)*x + (b+b-2)*g - G) + l*((b+b)*x-g)
    = ((b+b+h*h)+(b+b+b+b-1-b*b)+l*(b+b)+(h+h)*c+C)*x := by
  rw [show f = g + c*x by omega, show F = G + (c*g+C*x) by omega, hl]
  collectTerms

-- Scale all three moduli by a common denominator d.
theorem crossPenalty (x y z d : Int) :
    (x*y+z*d)*(d*d+x*z)*(d*d+y*z) - (d*d*d+x*y*z)*(x+z)*(y+z)*d =
    z*(d-x)*(d-y)*(d-z)*(d*d-x*y) := by
  collectTerms

theorem strictCross (x y z d : Int) (hx : 0 < x) (hxd : x < d)
    (hyd : y < d) (hz : 0 < z) (hzd : z < d) :
    (d*d*d+x*y*z)*(x+z)*(y+z)*d < (x*y+z*d)*(d*d+x*z)*(d*d+y*z) := by
  have ha := Int.mul_lt_mul_of_pos_left hyd hx
  have hb := Int.mul_lt_mul_of_pos_right hxd (show 0 < d by omega)
  have hc := Int.mul_pos hz (show 0 < d-x by omega)
  have he := Int.mul_pos hc (show 0 < d-y by omega)
  have hf := Int.mul_pos he (show 0 < d-z by omega)
  have hg := Int.mul_pos hf (show 0 < d*d-x*y by omega)
  rw [← crossPenalty] at hg
  omega

theorem schurEnergy (u v r d : Int) :
    (d+r)*(d+r)*(u*u+v*v) -
    ((d*u+r*v)*(d*u+r*v)+(d*v+r*u)*(d*v+r*u)) =
    (d*r+d*r)*(u-v)*(u-v) := by
  collectTerms

def H (b : Int) : Nat → Int
  | 0 => 1
  | 1 => b+1
  | n+2 => (b+1)*H b (n+1) - b*H b n

theorem liftStep (b : Int) (n : Nat) :
    H b (n+1) = b*H b n + 1 := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H.eq_3 b n, ih]
    collectTerms

theorem liftGeometric (b : Int) (n : Nat) :
    (b-1)*H b n = b^(n+1)-1 := by
  induction n with
  | zero => simp [H, Int.pow_succ]
  | succ n ih =>
    rw [liftStep, Int.pow_succ b (n+1),
        show b^(n+1) = (b-1)*H b n + 1 by omega]
    collectTerms

theorem dualBarrier (K L A B error : Int)
    (k : 0 < K) (l : K ≤ L) (x : 0 ≤ A) (e : 0 ≤ error)
    (h : error + L*A = K*B) :
    A ≤ B ∧ (A = B → error = 0) := by
  have hh := Int.mul_le_mul_of_nonneg_right l x
  constructor
  · apply Int.le_of_mul_le_mul_left _ k
    omega
  · intro hx
    subst B
    omega

theorem dualGap (K W A B E : Int)
    (hw : 0 < W) (h : E ≤ K*(B-A)) (hr : A*A ≤ W*E) :
    A*A ≤ W*K*(B-A) := by
  rw [Int.mul_assoc]
  exact Int.le_trans hr (Int.mul_le_mul_of_nonneg_left h (by omega))

theorem schurNorm (u v r d : Int) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (d*u+r*v)*(d*u+r*v)+(d*v+r*u)*(d*v+r*u) ≤ (d+r)*(d+r)*(u*u+v*v) := by
  have hs : 0 ≤ (u-v)*(u-v) := by
    by_cases h : 0 ≤ u-v
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(u-v) := by omega
      rw [← Int.neg_mul_neg (u-v) (u-v)]
      exact Int.mul_nonneg h' h'
  have h := Int.mul_nonneg hd hr
  have := Int.mul_nonneg (show 0 ≤ d*r+d*r by omega) hs
  rw [← Int.mul_assoc, ← schurEnergy] at this
  omega

theorem unimodalStep (n k u v : Nat) (hu : 0 < u)
    (h : (n+k+1)*v = (n-k)*u) : v < u := by
  have hlt : n-k < n+k+1 := by omega
  have := Nat.mul_lt_mul_of_pos_right hlt hu
  rw [← h] at this
  exact Nat.lt_of_mul_lt_mul_left this

theorem strictProduct (a b c d : Nat) (h : a < b) (hc : 0 < c) (hcd : c ≤ d) :
    a*c < b*d :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hc) (Nat.mul_le_mul_left b hcd)

theorem chargedHeight (a j k : Nat) :
    a*j*k > j+k ↔ (a*j-1)*k > j ∧ a*j > 0 := by
  by_cases hp : 0 < a*j
  · have eq : a*j*k = (a*j-1)*k+k := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel hp]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hz : a*j = 0 := by omega
    rw [hz, Nat.zero_mul]
    omega

theorem chargeStep (y a : Int) (i j : Nat) :
    charge y a i (j+2) = y*charge y a i (j+1) - charge y a i j := by
  unfold charge
  erw [U.eq_3 y (i+j+1), U.eq_3 y j, show i+(j+1) = i+j+1 by omega]
  collectTerms

theorem normBarrier (r A B E : Int)
    (h : A ≤ (1+r)*(1+r)*B) (hB : B+1 ≤ E) :
    A + (1+r)*(1+r) ≤ (1+r)*(1+r)*E := by
  have hs : 0 ≤ (1+r)*(1+r) := by
    by_cases h' : 0 ≤ 1+r
    · exact Int.mul_nonneg h' h'
    · have h'' : 0 ≤ -(1+r) := by omega
      rw [← Int.neg_mul_neg (1+r) (1+r)]
      exact Int.mul_nonneg h'' h''
  have := Int.mul_le_mul_of_nonneg_left hB hs
  rw [Int.mul_add, Int.mul_one] at this
  omega

def cubic (t x : Int) := x*x*x - t*x*x - (t+1)*x - 1
def reversedCubic (t x : Int) := 1 - t*x - (t+1)*x*x - x*x*x

theorem perturbFactor (x t s : Int) (n : Nat) :
    (x-1)*(x^n*cubic t x - reversedCubic t x) - s*x*(x*x-1) =
    (x-1)*((x^n+1)*cubic t x + (t+t+1-s)*x*(x+1)) := by
  unfold cubic reversedCubic
  collectTerms

theorem oddOrientation (t q : Int) (ht : 0 ≤ t) :
    let c := t+t+1
    c*(t+1) ≤ c*q ∨ c*(t+1) ≤ c*c-c*q := by
  let c := t+t+1
  have hc : 0 ≤ c := by unfold c; omega
  by_cases h : t+1 ≤ q
  · exact Or.inl (Int.mul_le_mul_of_nonneg_left h hc)
  · apply Or.inr
    have hh : t+1 ≤ c-q := by unfold c; omega
    have := Int.mul_le_mul_of_nonneg_left hh hc
    rw [Int.mul_sub] at this
    exact this

end Barriers
