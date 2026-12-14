import Mathlib

namespace PM13C210000
open Finset

def invGuess : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, a, b => if b ≤ 1 then a-1 else (a*(b-invGuess k b (a % b))-1)/b

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && scan f k

def fullScan (f : ℕ → Bool) (n : ℕ) :=
  scan (fun i => scan (fun j => f (512*i+j)) (min 512 (n-512*i))) (n/512+1)

def nonres (p m x : ℕ) := (m >>> (x % p)) % 2 == 0

def fastSquare (s P : ℕ) :=
  let D := s*s-4*P
  nonres 105 0x1808328041100a409042218213 D ||
  nonres 143 0x24420611901906682501a304500ec1521b D ||
  nonres 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 D ||
  nonres 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 D ||
  (Nat.sqrt D)^2 + 4*P != s*s

def noDiv (a b y : ℕ) := (a*b+(a-b)) % ((a-b)*y-a) != 0

def pair (a b l : ℕ) :=
  let d := a-b
  let v := a/d+1
  let L := max (l+1) v
  let X := max L (v + Nat.sqrt (4*v*v/d))
  let z := invGuess 96 (4*a) b
  let P := X*(a*(X-1)+1)/(d*X-a)
  decide (0 < z) && decide (z ≤ 4*a) && (b*z+1) % (4*a)==0 &&
    fullScan (fun j =>
      let w := 6*(L/6+j)
      noDiv a b (w+1) && noDiv a b (w+5)) (X/6+1-L/6) &&
    fullScan (fun j =>
      let M := z+4*a*j
      fastSquare ((d*M+a-1)/a) M) ((P+4*a-z)/(4*a))

theorem scan_false {f : ℕ → Bool} {k j : ℕ} (hj : j < k) (hf : f j = false) :
    scan f k = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [ih h, Bool.and_false]
    · rw [← h, hf, Bool.false_and]


theorem scan_get {f : ℕ → Bool} {n j : ℕ} (hj : j < n) (h : scan f n = true) :
    f j = true := by
  cases hfj : f j
  · rw [scan_false hj hfj] at h
    contradiction
  · rfl

theorem full_get {f : ℕ → Bool} {n j : ℕ} (hj : j < n) (h : fullScan f n = true) :
    f j = true := by
  unfold fullScan at h
  have hh := scan_get (show j/512 < n/512+1 by omega) h
  have h' := scan_get (show j % 512 < min 512 (n-512*(j/512)) by omega) hh
  rwa [show 512*(j/512)+j % 512=j by omega] at h'

theorem nonres_sq (x p m : ℕ) (hp : 0 < p)
    (h : scan (fun i => !(nonres p m (i*i))) p = true) : nonres p m (x*x) = false := by
  have h' := scan_get (Nat.mod_lt x hp) h
  simp only [Bool.not_eq_true', nonres] at h'
  unfold nonres
  rw [Nat.mul_mod x x p]
  exact h'

theorem square_105 (x : ℕ) : nonres 105 0x1808328041100a409042218213 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_143 (x : ℕ) : nonres 143 0x24420611901906682501a304500ec1521b (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_323 (x : ℕ) : nonres 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem square_667 (x : ℕ) : nonres 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253 (x*x) = false :=
  nonres_sq x _ _ (by decide) (by decide +kernel)

theorem sum_identity {a b x y : ℕ} (hgt : b < a) (hx : 0 < x) (hy : 0 < y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    (a-b)*(x*y)+a = a*(x+y)+1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  simp only [Nat.succ_sub_one] at he
  linarith only [he, congrArg (fun v => v * ((x+1)*(y+1))) (Nat.sub_add_cancel hgt.le)]

theorem square_false {a b x y : ℕ} (hgt : b < a) (hx : 0 < x) (hy : 0 < y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    fastSquare (((a-b)*(x*y)+a-1)/a) (x*y) = false := by
  obtain ⟨d,hd⟩ : ∃ d, (x+y)*(x+y) = d*d + 4*(x*y) := by
    rcases le_total x y with h | h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨d, by ring⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨d, by ring⟩
  rw [sum_identity hgt hx hy he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < a)]
  simp only [fastSquare, hd, Nat.add_sub_cancel, square_105, square_143, square_323,
    square_667, Nat.sqrt_eq, pow_two, bne_self_eq_false, Bool.or_false]

theorem split_bound {a b x y X : ℕ} (hgt : b < a) (hp : 0 < X)
    (hpos : a < (a-b)*X) (hx : X ≤ x) (hy : X ≤ y)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    x*y ≤ X*(a*(X-1)+1)/((a-b)*X-a) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpos)).mpr
  have hxy : X*(x+y) ≤ x*y + X*X := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
    nlinarith
  have hs := sum_identity hgt (hp.trans_le hx) (hp.trans_le hy) he
  linarith only [Nat.mul_le_mul_left a hxy, congrArg (fun t => X*t) hs,
    congrArg (fun t => x*y*t) (Nat.sub_add_cancel hpos.le),
    congrArg (fun t => a*X*t) (Nat.sub_add_cancel hp)]

theorem inverse_lower {a b P z : ℕ} (hP : 0 < P) (hz : z ≤ a)
    (hd : a ∣ b*z+1) (hv : a ∣ b*P+1) : z ≤ P := by
  by_contra! h
  have hm : a ∣ z - P := by
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hv z) (dvd_mul_of_dvd_right hd P)
    rwa [show z*(b*P+1) = b*z*P+z by ring,
         show P*(b*z+1) = b*z*P+P by ring, Nat.add_sub_add_left] at hdiff
  have := Nat.le_of_dvd (by omega : 0 < z - P) hm
  omega


theorem inverse_index {a b P z : ℕ} (hP : 0 < P) (hz : z ≤ a)
    (hd : a ∣ b*z+1) (hv : a ∣ b*P+1) : ∃ i, P = z+a*i := by
  have hle := inverse_lower hP hz hd hv
  have hm : a ∣ P-z := by
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hd P) (dvd_mul_of_dvd_right hv z)
    rwa [show P*(b*z+1) = b*z*P+P by ring,
         show z*(b*P+1) = b*z*P+z by ring, Nat.add_sub_add_left] at hdiff
  obtain ⟨i,hi⟩ := hm
  exact ⟨i, by omega⟩

theorem pair_false {a b x y l : ℕ} (hgt : b < a) (hxl : l < x)
    (hxy : x ≤ y) (h6 : x % 6 = 1 ∨ x % 6 = 5) (hoddx : 2 ∣ x-1) (hoddy : 2 ∣ y-1)
    (hxlo : a/(a-b) < x)
    (he : a*(x-1)*(y-1) = b*x*y+1) :
    pair a b l = false := by
  let d := a-b
  let v := a/d+1
  let L := max (l+1) v
  let X := max L (v + Nat.sqrt (4*v*v/d))
  let z := invGuess 96 (4*a) b
  let P := X*(a*(X-1)+1)/(d*X-a)
  have ha : 0 < a := by omega
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hd := Nat.sub_pos_of_lt hgt
  have hXL : L ≤ X := le_max_left _ _
  have hv : v ≤ L := le_max_right _ _
  have hp : 0 < X := by unfold v at hv; omega
  have hl : L ≤ x := max_le hxl hxlo
  apply Bool.eq_false_iff.mpr
  intro heval
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at heval
  obtain ⟨⟨⟨⟨_, hz⟩, hm⟩, hleft⟩, hright⟩ := heval
  by_cases hxx : x < X
  · have hb := full_get (show x/6-L/6 < X/6+1-L/6 by omega) hleft
    change (noDiv a b (6*(L/6+(x/6-L/6))+1) && noDiv a b (6*(L/6+(x/6-L/6))+5)) = true at hb
    rw [Nat.add_sub_of_le (by omega : L/6 ≤ x/6)] at hb
    have bad : noDiv a b x = true := by
      rcases h6 with h | h
      · have hv' := (Bool.and_eq_true _ _).mp hb |>.1
        rwa [show 6*(x/6)+1=x by omega] at hv'
      · have hv' := (Bool.and_eq_true _ _).mp hb |>.2
        rwa [show 6*(x/6)+5=x by omega] at hv'
    unfold noDiv at bad
    have ht : a*(x-1)*y = b*x*y+1 + a*(x-1) := by
      rw [← he, ← mul_add_one, show y-1+1=y by omega]
    have hdiv : a*(x-1)-b*x ∣ a*(x-1)+1 := by
      refine ⟨y, ?_⟩
      rw [Nat.sub_mul, ht]
      omega
    have hdx : a < (a-b)*x := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp hxlo
    have hq : (a-b)*x-a = a*(x-1)-b*x := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one]
      omega
    rw [← hq] at hdiv
    have hid : (a-b)*(a*(x-1)+1) = a*((a-b)*x-a) + (a*b+(a-b)) := by
      have h₁ := congrArg (fun t => a*t) (Nat.sub_add_cancel hdx.le)
      have h₂ := congrArg (fun t => a*t) (Nat.sub_add_cancel hgt.le)
      have h₃ := congrArg (fun t => (a-b)*a*t) (Nat.sub_add_cancel (show 1 ≤ x from hx))
      linarith only [h₁,h₂,h₃]
    have hw := dvd_mul_of_dvd_right hdiv (a-b)
    rw [hid] at hw
    have hb' := (Nat.dvd_add_right (dvd_mul_left _ a)).mp hw
    rw [Nat.mod_eq_zero_of_dvd hb'] at bad
    contradiction
  have hh : 4*a ∣ b*(x*y)+1 := by
    rw [← mul_assoc, ← he, mul_assoc, mul_comm 4]
    exact Nat.mul_dvd_mul (dvd_refl a) (Nat.mul_dvd_mul hoddx hoddy)
  obtain ⟨i, hi⟩ := inverse_index (Nat.mul_pos hx hy) hz (Nat.dvd_of_mod_eq_zero hm) hh
  have hdx : a < d*X := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (hv.trans hXL)
  have hpx : x*y ≤ P :=
    split_bound hgt hp hdx (le_of_not_gt hxx) ((le_of_not_gt hxx).trans hxy) he
  have hidx : i < (P+4*a-z)/(4*a) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*a)).mpr
    rw [Nat.succ_mul, mul_comm i]
    change x*y = z + 4*a*i at hi
    omega
  have bad := full_get hidx hright
  change fastSquare ((d*(z+4*a*i)+a-1)/a) (z+4*a*i) = true at bad
  change x*y = z+4*a*i at hi
  rw [← hi, square_false hgt hx hy he] at bad
  contradiction
def wheel (f : ℕ → Bool) (t H : ℕ) :=
  if H < t then true else
    fullScan (fun j =>
      let v := 6*(t/6+j)
      (v+1 < t || H < v+1 || f (v+1)) &&
      (v+5 < t || H < v+5 || f (v+5))) (H/6-t/6+1)

theorem sieve_gcd {p m : ℕ} (hp : p.Prime) (hmp : m < p) : p.gcd m.factorial ≤ 1 := by
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m.factorial) with h | h
  · exact h.le
  · have hd := Nat.gcd_dvd_right p m.factorial
    rw [h] at hd
    exact (hmp.not_ge (hp.dvd_factorial.mp hd)).elim

theorem wheel_get {f : ℕ → Bool} {t H p : ℕ} (ht : t ≤ p) (hh : p ≤ H)
    (hp : p.Prime) (h7 : 7 < p) (hw : wheel f t H = true) : f p = true := by
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  have h2 := hp.eq_two_or_odd
  unfold wheel at hw
  rw [ite_eq_right (by omega : ¬ H < t)] at hw
  have hw' := full_get (show p/6-t/6 < H/6-t/6+1 by omega) hw
  have hp' : p % 6=1 ∨ p % 6=5 := by omega
  rw [Nat.add_sub_of_le (by omega : t/6 ≤ p/6)] at hw'
  rcases hp' with h | h
  · have hv := (Bool.and_eq_true _ _).mp hw' |>.1
    rw [show 6*(p/6)+1=p by omega] at hv
    simpa only [show ¬ p < t by omega, show ¬ H < p by omega, decide_false, Bool.false_or] using hv
  · have hv := (Bool.and_eq_true _ _).mp hw' |>.2
    rw [show 6*(p/6)+5=p by omega] at hv
    simpa only [show ¬ p < t by omega, show ¬ H < p by omega, decide_false, Bool.false_or] using hv

theorem lower {A B t : ℕ} (hgt : B < A) (h : B * t < A * (t - 1)) (ht : 0 < t) :
    A / (A - B) < t := by
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hgt)).mpr
  linarith only [h, congrArg (fun v => t * v) (Nat.sub_add_cancel hgt.le),
    congrArg (fun v => A * v) (Nat.sub_add_cancel ht)]


def triple (x : ℕ) : Bool :=
  let a := 56111616*(x-1)
  let b := 56111237*x
  1 < a.gcd b || 1 < x.gcd (Nat.factorial 511) || pair a b x

def NoTriple (lo hi : ℕ) :=
  ∀ x y z : ℕ, lo ≤ x → x < hi → x < y → y < z → x.Prime → y.Prime → z.Prime →
    56111616 * (x-1) * (y-1) * (z-1) ≠ 56111237 * x * y * z + 1

theorem triple_false {x y z : ℕ} (hxl : 511 < x) (hxy : x < y) (hyz : y < z)
    (hpx : x.Prime) (hpy : y.Prime) (hpz : z.Prime)
    (he : 56111616 * (x-1) * (y-1) * (z-1) = 56111237 * x * y * z + 1) :
    triple x = false := by
  let a := 56111616*(x-1)
  let b := 56111237*x
  change a*(y-1)*(z-1) = b*y*z+1 at he
  have hg : a.gcd b ≤ 1 := by
    apply Nat.le_of_dvd Nat.one_pos
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) y) z)).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _) _
  have ha : b*y < a*(y-1) := by
    by_contra! h
    have := Nat.mul_le_mul h (Nat.sub_le z 1)
    omega
  have hb : b < a := by
    by_contra! h
    have := Nat.mul_le_mul h (Nat.sub_le y 1)
    omega
  have hy3 : ¬ 3 ∣ y := by
    intro hd
    have := hpy.eq_one_or_self_of_dvd 3 hd
    omega
  have hy2 := hpy.eq_two_or_odd
  have hz2 := hpz.eq_two_or_odd
  have hpair := pair_false hb hxy hyz.le (by omega) (by omega) (by omega)
    (lower hb ha hpy.pos) he
  change (1 < a.gcd b || 1 < x.gcd (Nat.factorial 511) || pair a b x) = false
  simp [hpair, not_lt.mpr hg, not_lt.mpr (sieve_gcd hpx hxl)]

theorem piece {lo hi : ℕ} (hl : 511 < lo)
    (hw : wheel triple lo (hi-1) = true) : NoTriple lo hi := by
  intro x y z hxl hxh hxy hyz hpx hpy hpz he
  have hh := wheel_get hxl (by omega : x ≤ hi-1) hpx (by omega) hw
  rw [triple_false (hl.trans_le hxl) hxy hyz hpx hpy hpz he] at hh
  contradiction

theorem combine {lo mid hi : ℕ} (ha : NoTriple lo mid) (hb : NoTriple mid hi) :
    NoTriple lo hi := by
  intro x y z hxl hxh
  rcases lt_or_ge x mid with h | h
  · exact ha x y z hxl h
  · exact hb x y z h hxh

theorem section210000 : NoTriple 210000 212500 := piece (by decide) (by decide +kernel)
theorem section212500 : NoTriple 212500 215000 := piece (by decide) (by decide +kernel)
theorem section215000 : NoTriple 215000 217500 := piece (by decide) (by decide +kernel)
theorem section217500 : NoTriple 217500 220000 := piece (by decide) (by decide +kernel)
theorem section220000 : NoTriple 220000 222500 := piece (by decide) (by decide +kernel)
theorem section222500 : NoTriple 222500 225000 := piece (by decide) (by decide +kernel)
theorem section225000 : NoTriple 225000 227500 := piece (by decide) (by decide +kernel)
theorem section227500 : NoTriple 227500 230000 := piece (by decide) (by decide +kernel)
theorem section230000 : NoTriple 230000 232500 := piece (by decide) (by decide +kernel)
theorem section232500 : NoTriple 232500 235000 := piece (by decide) (by decide +kernel)
theorem section235000 : NoTriple 235000 237500 := piece (by decide) (by decide +kernel)
theorem section237500 : NoTriple 237500 240000 := piece (by decide) (by decide +kernel)
theorem section240000 : NoTriple 240000 242500 := piece (by decide) (by decide +kernel)
theorem section242500 : NoTriple 242500 245000 := piece (by decide) (by decide +kernel)
theorem section245000 : NoTriple 245000 247500 := piece (by decide) (by decide +kernel)
theorem section247500 : NoTriple 247500 250000 := piece (by decide) (by decide +kernel)
theorem section250000 : NoTriple 250000 252500 := piece (by decide) (by decide +kernel)
theorem section252500 : NoTriple 252500 255000 := piece (by decide) (by decide +kernel)
theorem section255000 : NoTriple 255000 257500 := piece (by decide) (by decide +kernel)
theorem section257500 : NoTriple 257500 260000 := piece (by decide) (by decide +kernel)
theorem section260000 : NoTriple 260000 264000 := piece (by decide) (by decide +kernel)
theorem section264000 : NoTriple 264000 268000 := piece (by decide) (by decide +kernel)
theorem section268000 : NoTriple 268000 272000 := piece (by decide) (by decide +kernel)
theorem section272000 : NoTriple 272000 276000 := piece (by decide) (by decide +kernel)
theorem section276000 : NoTriple 276000 280000 := piece (by decide) (by decide +kernel)
theorem section280000 : NoTriple 280000 284000 := piece (by decide) (by decide +kernel)
theorem section284000 : NoTriple 284000 288000 := piece (by decide) (by decide +kernel)
theorem section288000 : NoTriple 288000 292000 := piece (by decide) (by decide +kernel)
theorem section292000 : NoTriple 292000 296000 := piece (by decide) (by decide +kernel)
theorem section296000 : NoTriple 296000 300000 := piece (by decide) (by decide +kernel)
theorem section300000 : NoTriple 300000 312000 := piece (by decide) (by decide +kernel)
theorem section312000 : NoTriple 312000 324000 := piece (by decide) (by decide +kernel)
theorem section324000 : NoTriple 324000 336000 := piece (by decide) (by decide +kernel)
theorem section336000 : NoTriple 336000 348000 := piece (by decide) (by decide +kernel)
theorem section348000 : NoTriple 348000 360000 := piece (by decide) (by decide +kernel)
theorem section360000 : NoTriple 360000 372000 := piece (by decide) (by decide +kernel)
theorem section372000 : NoTriple 372000 384000 := piece (by decide) (by decide +kernel)
theorem section384000 : NoTriple 384000 396000 := piece (by decide) (by decide +kernel)
theorem section396000 : NoTriple 396000 408000 := piece (by decide) (by decide +kernel)
theorem section408000 : NoTriple 408000 420000 := piece (by decide) (by decide +kernel)
theorem section420000 : NoTriple 420000 432000 := piece (by decide) (by decide +kernel)
theorem section432000 : NoTriple 432000 444000 := piece (by decide) (by decide +kernel)
theorem section444000 : NoTriple 444000 444156 := piece (by decide) (by decide +kernel)

theorem segment : NoTriple 210000 444156 := (combine (combine (combine (combine (combine section210000 section212500) (combine section215000 (combine section217500 section220000))) (combine (combine section222500 section225000) (combine section227500 (combine section230000 section232500)))) (combine (combine (combine section235000 section237500) (combine section240000 (combine section242500 section245000))) (combine (combine section247500 (combine section250000 section252500)) (combine section255000 (combine section257500 section260000))))) (combine (combine (combine (combine section264000 section268000) (combine section272000 (combine section276000 section280000))) (combine (combine section284000 (combine section288000 section292000)) (combine section296000 (combine section300000 section312000)))) (combine (combine (combine section324000 section336000) (combine section348000 (combine section360000 section372000))) (combine (combine section384000 (combine section396000 section408000)) (combine section420000 (combine section432000 section444000))))))

end PM13C210000

theorem certified210000 : ∀ x y z : ℕ, 210000 ≤ x → x < 444156 → x < y → y < z → x.Prime → y.Prime → z.Prime →
      56111616 * (x-1) * (y-1) * (z-1) ≠ 56111237 * x * y * z + 1 := PM13C210000.segment

theorem main_result : ∀ x y z : ℕ, 210000 ≤ x → x < 444156 → x < y → y < z → x.Prime → y.Prime → z.Prime →
      56111616 * (x-1) * (y-1) * (z-1) ≠ 56111237 * x * y * z + 1 :=
by
  exact certified210000

#print axioms main_result
