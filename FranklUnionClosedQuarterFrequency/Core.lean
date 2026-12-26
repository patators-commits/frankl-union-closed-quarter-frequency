module

public import FranklUnionClosedQuarterFrequency.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic

@[expose] public section

open Finset Real

universe u

variable {n : Type*} [DecidableEq n]

noncomputable section

namespace Stage3Shunt

lemma closed_defect {F : Finset (Finset n)} {S : Finset n}
    (hu : IsUnionClosed F) (hs : S ∈ F) : A F S = ∅ := by
  ext Z
  simp only [A, mem_filter, notMem_empty, iff_false]
  exact fun h => h.2.2 (hu _ h.1 _ hs)

lemma pair_bound (F : Finset (Finset n)) (a b : n) :
    F.card ≤ (F.filter (fun X => a ∈ X)).card +
      (F.filter (fun X => b ∈ X)).card + (A F {a,b}).card := by
  let S : Finset n := {a,b}
  let M := F.filter (fun X => a ∉ X)
  let B := F.filter (fun X => b ∈ X)
  let f (X : Finset n) :=
    if b ∈ X ∨ X ∪ S ∉ F then X else X ∪ S
  let g (Y : Finset n) := if a ∈ Y then J S Y else Y
  have aux (X : Finset n) (hX : X ∈ M) :
      f X ∈ B ∪ A F S ∧ g (f X) = X := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hX
    by_cases hb : b ∈ X
    · rw [show f X = X by simp [f,hb]]
      exact ⟨mem_union.mpr (.inl (mem_filter.mpr ⟨hx,hb⟩)),
        by simp [g,ha]⟩
    have fix : J S X = X := by
      ext i
      by_cases ia : i = a
      · subst i
        simp [J,ha]
      by_cases ib : i = b
      · subst i
        simp [J,hb]
      simp [J,S,ia,ib]
    by_cases hj : X ∪ S ∈ F
    · rw [show f X = X ∪ S by simp [f,hb,hj]]
      refine ⟨mem_union.mpr (.inl (mem_filter.mpr ⟨hj,by simp [S]⟩)),?_⟩
      have e : J S (X ∪ S) = J S X := by
        ext i
        by_cases h : i ∈ S <;> simp [J,h]
      simp only [g,if_pos (show a ∈ X ∪ S by simp [S]),e,fix]
    · rw [show f X = X by simp [f,hj]]
      exact ⟨mem_union.mpr (.inr (mem_filter.mpr ⟨hx,fix,hj⟩)),
        by simp [g,ha]⟩
  have inj : M.card ≤ (B ∪ A F S).card := by
    apply card_le_card_of_injOn f
    · exact fun X h => (aux X h).1
    · exact fun X h Y k e =>
        (aux X h).2.symm.trans ((congrArg g e).trans (aux Y k).2)
  have hm := inj.trans (card_union_le B (A F S))
  have hp : (F.filter (fun X => a ∈ X)).card + M.card = F.card :=
    F.card_filter_add_card_filter_not (fun X : Finset n => a ∈ X)
  rw [Nat.add_assoc]
  exact hp.symm.le.trans (Nat.add_le_add (Nat.le_refl _) hm)

lemma splitT (s : Finset n) (i : n) (hi : i ∉ s)
    (f : Finset n → ℝ) :
    T (insert i s) f = T s f + T s (fun X => f (insert i X)) := by
  have hx (X : Finset n) (h : X ∈ s.powerset) : i ∉ X :=
    fun e => hi (mem_powerset.mp h e)
  have hp : (insert i s).powerset =
      s.powerset ∪ s.powerset.image (insert i) := by
    ext X
    simp only [mem_powerset,mem_union,mem_image]
    constructor
    · intro h
      by_cases e : i ∈ X
      · right
        refine ⟨X.erase i,?_,insert_erase e⟩
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact (mem_insert.mp (h hj)).resolve_left hne
      · left
        intro j hj
        exact (mem_insert.mp (h hj)).resolve_left
          (fun eq => e (eq ▸ hj))
    · rintro (h|⟨Y,h,rfl⟩)
      · exact fun j hj => mem_insert_of_mem (h hj)
      · intro j hj
        rcases mem_insert.mp hj with e | k
        · exact mem_insert.mpr (.inl e)
        · exact mem_insert.mpr (.inr (h k))
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro X h k
    obtain ⟨Y,_,rfl⟩ := mem_image.mp k
    exact hx _ h (mem_insert_self _ _)
  have hin : Set.InjOn (insert i) (↑s.powerset : Set (Finset n)) := by
    intro X h Y k e
    have z := congrArg (fun Z : Finset n => Z.erase i) e
    simpa [hx X h,hx Y k] using z
  unfold T
  rw [hp,sum_union hd,sum_image hin]

lemma cube (s : Finset n) (f : Finset n → ℝ) :
    T s f ^ 2 + W s f ≤ N s * Q s f ∧
    4 * N s * Q s f ≤ N s * E s f + 4 * T s f ^ 2 + 2 * W s f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp [T,Q,W,E,N]
    <;> nlinarith
  | @insert i s hi ih =>
    let b := fun X : Finset n => f (insert i X)
    let g := fun X : Finset n => b X - f X
    have hn : N (insert i s) = 2 * N s := by
      simp [N,card_powerset,card_insert_of_notMem hi,pow_succ]
      <;> ring
    have ht : T (insert i s) f = T s f + T s b := splitT s i hi f
    have hq : Q (insert i s) f = Q s f + Q s b :=
      splitT s i hi (fun X => f X ^ 2)
    have hg : T s g = T s b - T s f := by
      simp [T,g,sum_sub_distrib]
    have fresh (v : ℝ → ℝ) (hv : v 0 = 0) :
        T (insert i s) (fun X => v (d f i X)) =
        T s (fun X => v (g X)) := by
      rw [splitT s i hi]
      have z : T s (fun X => v (d f i X)) = 0 := by
        unfold T
        apply sum_eq_zero
        intro X h
        have e : i ∉ X := fun k => hi (mem_powerset.mp h k)
        simp [d,e,hv]
      rw [z,zero_add]
      unfold T
      apply sum_congr rfl
      intro X h
      have e : i ∉ X := fun k => hi (mem_powerset.mp h k)
      simp [d,g,b,e]
    have old (j : n) (hj : j ∈ s) (X : Finset n) :
        d f j (insert i X) = d b j X := by
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      have er : (insert i X).erase j = insert i (X.erase j) := by
        ext x
        simp only [mem_erase,mem_insert]
        grind
      simp [d,b,ne,er]
    have hw : W (insert i s) f + W s g =
        (T s b - T s f)^2 + 2 * (W s f + W s b) := by
      have di : D (insert i s) f i = T s b - T s f :=
        (fresh id rfl).trans hg
      unfold W
      rw [sum_insert hi,di,add_assoc]
      congr 1
      rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro j hj
      have dj : D (insert i s) f j = D s f j + D s b j := by
        unfold D
        rw [splitT s i hi]
        simp only [old j hj]
      have dg : D s g j = D s b j - D s f j := by
        unfold D T
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro X _
        by_cases e : j ∈ X <;> simp [d,g,e] <;> ring
      rw [dj,dg]
      ring
    have he : E (insert i s) f = Q s g + (E s f + E s b) := by
      have qi : Q (insert i s) (d f i) = Q s g :=
        fresh (fun x => x^2) (by norm_num)
      unfold E
      rw [sum_insert hi,qi,← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro j hj
      unfold Q
      rw [splitT s i hi]
      simp only [old j hj]
    have wg : 0 ≤ W s g := sum_nonneg (fun _ _ => sq_nonneg _)
    have ag := (ih g).1
    rw [hg] at ag
    rw [hn,ht,hq,he]
    constructor
    · linarith only [(ih f).1,(ih b).1,hw,wg]
    · linarith only [(ih f).2,(ih b).2,hw,ag]

lemma walsh_cover [Fintype n] (F : Finset (Finset n))
    (hcover : ∀ Z : Finset n, Z ∉ F → ∀ i j : n,
      Z.erase i ∈ F → Z.erase j ∈ F → i = j)
    (hbias : ∀ i : n,
      2 * (F.filter (fun X => i ∈ X)).card ≤ F.card)
    (hstrict : ∃ i : n,
      2 * (F.filter (fun X => i ∈ X)).card < F.card) :
    2 * F.card ≤ 2 ^ Fintype.card n := by
  let s : Finset n := univ
  let f := fun X : Finset n => if X ∈ F then (0 : ℝ) else 1
  have hf : s.powerset.filter (fun X => X ∈ F) = F := by
    ext X
    simp [s]
  have ht : T s f = N s - F.card := by
    have e : f = fun X => (1 : ℝ) - if X ∈ F then 1 else 0 := by
      funext X
      by_cases h : X ∈ F <;> simp [f,h]
    rw [e]
    unfold T N
    rw [sum_sub_distrib,← sum_filter,hf]
    simp
  have hq : Q s f = T s f := by
    unfold Q T
    apply sum_congr rfl
    intro X _
    by_cases h : X ∈ F <;> simp [f,h]
  have hd (i : n) : D s f i =
      (F.card : ℝ) - 2 * (F.filter (fun X => i ∈ X)).card := by
    let v := fun X : Finset n =>
      (if X ∈ F then (1 : ℝ) else 0) -
      2 * (if X ∈ F then (if i ∈ X then (1 : ℝ) else 0) else 0)
    have e : D s f i = T s v := by
      have h : i ∈ s := mem_univ _
      unfold D
      conv_lhs => rw [← insert_erase h]
      conv_rhs => rw [← insert_erase h]
      have ni : i ∉ s.erase i := by simp
      rw [splitT _ _ ni,splitT _ _ ni]
      unfold T
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro X hx
      have k : i ∉ X := fun z => ni (mem_powerset.mp hx z)
      by_cases a : X ∈ F <;> by_cases b : insert i X ∈ F <;>
        simp [d,v,f,k,a,b] <;> norm_num
    rw [e]
    unfold T v
    rw [sum_sub_distrib,← mul_sum,← sum_filter,hf,← sum_filter,hf,
      ← sum_filter]
    simp
  have dp (i : n) : 0 ≤ D s f i := by
    rw [hd,sub_nonneg]
    exact_mod_cast hbias i
  have du (i : n) : D s f i ≤ T s f := by
    unfold D T
    apply sum_le_sum
    intro X _
    have v (Y : Finset n) : 0 ≤ f Y := by
      unfold f
      split <;> norm_num
    by_cases e : i ∈ X
    · simp only [d,if_pos e]
      exact sub_le_self _ (v _)
    · simpa [d,e] using v X
  let z := ∑ i ∈ s, D s f i
  have wz : W s f ≤ T s f * z := by
    unfold W z
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (du i) (dp i)
  have ez : E s f + z ≤ 2 * T s f := by
    unfold E z Q D T
    rw [← sum_add_distrib]
    simp only [← sum_add_distrib]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro X _
    by_cases hx : X ∈ F
    · have neg (i : n) : d f i X ^ 2 + d f i X = 0 := by
        by_cases h : i ∈ X <;> by_cases k : X.erase i ∈ F <;>
          simp [d,f,h,k,hx] <;> norm_num
      rw [sum_eq_zero (fun i _ => neg i)]
      simp [f,hx]
    by_cases ex : ∃ j ∈ s, X.erase j ∈ F
    · obtain ⟨j,hj,k⟩ := ex
      calc
        _ ≤ ∑ i ∈ s, if i = j then (2 : ℝ) else 0 := by
          apply sum_le_sum
          intro i _
          by_cases e : X.erase i ∈ F
          · have ij := hcover X hx i j e k
            subst i
            by_cases a : j ∈ X <;> norm_num [d,f,hx,k,a]
          · have ij : i ≠ j := fun h => e (h.symm ▸ k)
            by_cases a : i ∈ X <;> norm_num [d,f,hx,e,a,ij]
        _ = _ := by simp [hj,f,hx]
    · have zero (i : n) (hi : i ∈ s) : d f i X ^ 2 + d f i X = 0 := by
        have e : X.erase i ∉ F := fun h => ex ⟨i,hi,h⟩
        by_cases a : i ∈ X <;> simp [d,f,hx,e,a]
      rw [sum_eq_zero zero]
      simp [f,hx]
  obtain ⟨i,hi⟩ := hstrict
  have di : 0 < D s f i := by
    rw [hd,sub_pos]
    exact_mod_cast hi
  have mp := di.trans_le (du i)
  have zp : 0 ≤ z := sum_nonneg (fun j _ => dp j)
  have nn : 0 ≤ N s := by unfold N; positivity
  have ce := (cube s f).2
  rw [hq] at ce
  have bound : N s ≤ 2 * T s f := by
    by_contra! h
    have p := mul_pos (sub_pos.mpr h) (show 0 < 2*T s f + z by linarith)
    linarith only [ce,wz,mul_le_mul_of_nonneg_left ez nn,p]
  have e : N s = (2 : ℝ) ^ Fintype.card n := by
    simp [N,s,card_powerset]
  have r : 2 * (F.card : ℝ) ≤ 2 ^ Fintype.card n := by
    linarith only [bound,ht,e]
  exact_mod_cast r

lemma Lmul (x y : ℝ) : L (x*y) = x*L y + y*L x := by
  by_cases hx : x = 0
  · simp [L,hx]
  by_cases hy : y = 0
  · simp [L,hy]
  unfold L
  rw [log_mul hx hy]
  ring

lemma tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    L a + a * log b ≤ b - a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,L,hb.le]
  have e := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos hb h)) h.le
  rw [log_div hb.ne' h.ne',sub_mul (b/a) 1 a,
    div_mul_cancel₀ b h.ne'] at e
  unfold L
  linarith

lemma binary {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ 1) (uy : y ≤ 1) :
    2 * (x*H y + y*H x) ≤ 3*H (x*y) := by
  rcases hx.eq_or_lt with a|a
  · simp [← a,H,L]
  rcases hy.eq_or_lt with b|b
  · simp [← b,H,L]
  by_cases e : x*y = 1
  · have xx : x = 1 := by nlinarith
    have yy : y = 1 := by nlinarith
    simp [xx,yy,H,L]
  have z : 0 < 1-x*y := by
    have h : x*y ≤ 1 := by nlinarith
    exact sub_pos.mpr (lt_of_le_of_ne h e)
  have tx := mul_le_mul_of_nonneg_left (tangent (sub_nonneg.mpr uy) z) hx
  have ty := mul_le_mul_of_nonneg_left (tangent (sub_nonneg.mpr ux) z) hy
  have lx := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a)
    (mul_nonneg hx hy)
  have ly := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos b)
    (mul_nonneg hx hy)
  have lz := log_le_sub_one_of_pos z
  have p := mul_le_mul_of_nonneg_left lz (show 0 ≤ 2-x-y by linarith)
  have q := mul_le_mul_of_nonneg_left
    (show log (1-x*y) ≤ 0 by nlinarith)
    (mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy))
  unfold H
  rw [Lmul]
  unfold L at *
  linarith only [tx,ty,lx,ly,p,q]

lemma normalize {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ a = (a+b)*x ∧
      b = (a+b)*(1-x) ∧ B a b = (a+b)*H x := by
  let x := a/(a+b)
  have ax : a = (a+b)*x := (mul_div_cancel₀ _ hp.ne').symm
  have bx : b = (a+b)*(1-x) := by linarith
  refine ⟨x,div_nonneg ha hp.le,(div_le_iff₀ hp).mpr (by linarith),ax,bx,?_⟩
  have ea := Lmul (a+b) x
  have eb := Lmul (a+b) (1-x)
  rw [← ax] at ea
  rw [← bx] at eb
  unfold B H
  linarith

lemma cross {t p z : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hz : 0 < z) (h : 0 < p ∨ t = 0) :
    L t + t*(log p - log z) ≤ p/z-t := by
  rcases h with h|h
  · have a := tangent ht (div_pos h hz)
    rw [log_div h.ne' hz.ne'] at a
    exact a
  · simpa [h,L] using div_nonneg hp hz.le

lemma scalar {a b c d p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (u : 0 < a+b) (v : 0 < c+d) (w : 0 < p+q)
    (p0 : 0 < p ∨ a = 0 ∨ c = 0)
    (q0 : 0 < q ∨ b = 0 ∧ d = 0) :
    2*(c*B a b + a*B c d) +
      3*(a*c*log p + (a*d+b*c+b*d)*log q) ≤
      3*(a+b)*(c+d)*log (p+q) := by
  obtain ⟨x,hx,ux,ax,bx,ab⟩ := normalize ha hb u
  obtain ⟨y,hy,uy,cy,dy,cd⟩ := normalize hc hd v
  have t := mul_nonneg hx hy
  have l : 0 ≤ 1-x*y := by nlinarith
  have ep : 0 < p ∨ x*y = 0 := by
    rcases p0 with h|h|h
    · exact .inl h
    · have e := (mul_eq_zero.mp (ax.symm.trans h)).resolve_left u.ne'
      simp [e]
    · have e := (mul_eq_zero.mp (cy.symm.trans h)).resolve_left v.ne'
      simp [e]
  have eq : 0 < q ∨ 1-x*y = 0 := by
    rcases q0 with h|⟨h,k⟩
    · exact .inl h
    have e := (mul_eq_zero.mp (bx.symm.trans h)).resolve_left u.ne'
    have f := (mul_eq_zero.mp (dy.symm.trans k)).resolve_left v.ne'
    simp [show x = 1 by linarith,show y = 1 by linarith]
  have cp := cross t hp w ep
  have cq := cross l hq w eq
  have one : p/(p+q)+q/(p+q) = 1 := by
    rw [← add_div,div_self w.ne']
  have base : 2*(x*H y+y*H x) +
      3*(x*y*log p+(1-x*y)*log q) ≤ 3*log (p+q) := by
    have h := binary hx hy ux uy
    unfold H at h ⊢
    linarith only [h,cp,cq,one]
  have e := mul_le_mul_of_nonneg_left base (mul_pos u v).le
  rw [ab,cd]
  generalize a + b = m at ax bx e ⊢
  generalize c + d = n' at cy dy e ⊢
  rw [ax,bx,cy,dy]
  linarith only [e]

lemma rs (i : n) (F : Finset (Finset n)) :
    r (lo i F) + r (hi i F) = r F := by
  unfold r lo hi
  rw [add_comm]
  exact_mod_cast F.card_filter_add_card_filter_not (fun X : Finset n => i ∈ X)

lemma rp (F : Finset (Finset n)) : 0 ≤ r F := by unfold r; positivity

lemma rn (F : Finset (Finset n)) : 0 < r F ↔ F.Nonempty := by
  unfold r
  exact_mod_cast (card_pos : 0 < F.card ↔ F.Nonempty)

lemma Bpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ B a b := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,B,L]
  rcases hb.eq_or_lt with k|k
  · simp [← k,B,L]
  have x := mul_le_mul_of_nonneg_left
    (log_le_log h (show a ≤ a+b by linarith)) ha
  have y := mul_le_mul_of_nonneg_left
    (log_le_log k (show b ≤ a+b by linarith)) hb
  unfold B L
  linarith

lemma step (i : n) (l : List n) (F G : Finset (Finset n)) :
    U (i::l) F G = r (lo i G)*B (r (lo i F)) (r (hi i F)) +
      U l (lo i F) G + U l (hi i F) G := by
  unfold U
  simp only [C,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma part (i : n) (l : List n) (F G : Finset (Finset n)) :
    U l F G = U l F (lo i G) + U l F (hi i G) := by
  unfold U lo hi
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  by_cases h : i ∈ X <;> simp [h]

lemma emptyU (l : List n) (G : Finset (Finset n)) :
    U l ∅ G = 0 := by
  induction l with
  | nil => simp [U,C]
  | cons i l ih => rw [step]; simp [lo,hi,r,B,L,ih]

lemma chain (l : List n) (F G K : Finset (Finset n))
    (j : Join F G K) :
    2*(U l F G + U l G F) ≤ 3*r F*r G*log (r K) := by
  induction l generalizing F G K with
  | nil =>
    have h : 0 ≤ log (r K) := by
      by_cases e : K.card = 0
      · simp [r,e]
      exact log_nonneg (by unfold r; exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)
    simp only [U,C,sum_const_zero,add_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rp F))
      (rp G)) h
  | cons i l ih =>
    by_cases ef : F = ∅
    · subst F
      rw [emptyU]
      simp [U,r]
    by_cases eg : G = ∅
    · subst G
      rw [emptyU]
      simp [U,r]
    obtain ⟨X,hX⟩ := ne_empty_iff_nonempty.mp ef
    obtain ⟨Y,hY⟩ := ne_empty_iff_nonempty.mp eg
    have a : Join (lo i F) (lo i G) (lo i K) := by
      intro P hp Q hq
      obtain ⟨p,u⟩ := mem_filter.mp hp
      obtain ⟨q,v⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨j _ p _ q,by simp [u,v]⟩
    have b : Join (lo i F) (hi i G) (hi i K) := by
      intro P hp Q hq
      obtain ⟨p,_⟩ := mem_filter.mp hp
      obtain ⟨q,v⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨j _ p _ q,mem_union.mpr (.inr v)⟩
    have c : Join (hi i F) (lo i G) (hi i K) := by
      intro P hp Q hq
      obtain ⟨p,u⟩ := mem_filter.mp hp
      obtain ⟨q,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨j _ p _ q,mem_union.mpr (.inl u)⟩
    have e : Join (hi i F) (hi i G) (hi i K) := by
      intro P hp Q hq
      obtain ⟨p,u⟩ := mem_filter.mp hp
      obtain ⟨q,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨j _ p _ q,mem_union.mpr (.inl u)⟩
    have p0 : 0 < r (lo i K) ∨ r (lo i F) = 0 ∨ r (lo i G) = 0 := by
      rcases (rp (lo i F)).eq_or_lt with h|h
      · exact .inr (.inl h.symm)
      rcases (rp (lo i G)).eq_or_lt with k|k
      · exact .inr (.inr k.symm)
      obtain ⟨P,p⟩ := (rn _).mp h
      obtain ⟨Q,q⟩ := (rn _).mp k
      exact .inl ((rn _).mpr ⟨_,a P p Q q⟩)
    have q0 : 0 < r (hi i K) ∨ r (hi i F) = 0 ∧ r (hi i G) = 0 := by
      by_cases h : 0 < r (hi i K)
      · exact .inl h
      right
      constructor
      · apply le_antisymm _ (rp _)
        by_contra! k
        obtain ⟨P,p⟩ := (rn _).mp k
        obtain ⟨p,u⟩ := mem_filter.mp p
        exact h ((rn _).mpr ⟨_,mem_filter.mpr
          ⟨j P p Y hY,mem_union.mpr (.inl u)⟩⟩)
      · apply le_antisymm _ (rp _)
        by_contra! k
        obtain ⟨Q,q⟩ := (rn _).mp k
        obtain ⟨q,u⟩ := mem_filter.mp q
        exact h ((rn _).mpr ⟨_,mem_filter.mpr
          ⟨j X hX Q q,mem_union.mpr (.inr u)⟩⟩)
    have z := scalar (rp (lo i F)) (rp (hi i F))
      (rp (lo i G)) (rp (hi i G)) (rp (lo i K)) (rp (hi i K))
      (by rw [rs]; exact (rn _).mpr ⟨X,hX⟩)
      (by rw [rs]; exact (rn _).mpr ⟨Y,hY⟩)
      (by rw [rs]; exact (rn _).mpr ⟨_,j X hX Y hY⟩) p0 q0
    rw [rs,rs,rs] at z
    rw [step,step,part i l (lo i F) G,part i l (hi i F) G,
      part i l (lo i G) F,part i l (hi i G) F]
    linarith only [z,ih _ _ _ a,ih _ _ _ b,ih _ _ _ c,ih _ _ _ e]

lemma lower (l : List n) (F G : Finset (Finset n)) (k : ℝ)
    (hm : ∀ i : n, k ≤ 4*r (lo i G))
    (sep : ∀ X ∈ F, ∀ Y ∈ F, (∀ i ∈ l, i ∈ X ↔ i ∈ Y) → X = Y) :
    -k*L (r F) ≤ 4*U l F G := by
  induction l generalizing F with
  | nil =>
    have h : F.card ≤ 1 := card_le_one.mpr
      (fun X hx Y hy => sep X hx Y hy (by simp))
    have e : F.card = 0 ∨ F.card = 1 := by omega
    rcases e with e|e <;> simp [U,C,L,r,e]
  | cons i l ih =>
    have a : ∀ X ∈ lo i F, ∀ Y ∈ lo i F,
        (∀ j ∈ l, j ∈ X ↔ j ∈ Y) → X = Y := by
      intro X hx Y hy q
      obtain ⟨x,u⟩ := mem_filter.mp hx
      obtain ⟨y,v⟩ := mem_filter.mp hy
      apply sep X x Y y
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · simp [u,v]
      · exact q _ h
    have b : ∀ X ∈ hi i F, ∀ Y ∈ hi i F,
        (∀ j ∈ l, j ∈ X ↔ j ∈ Y) → X = Y := by
      intro X hx Y hy q
      obtain ⟨x,u⟩ := mem_filter.mp hx
      obtain ⟨y,v⟩ := mem_filter.mp hy
      apply sep X x Y y
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · simp [u,v]
      · exact q _ h
    have p := mul_le_mul_of_nonneg_right (hm i)
      (Bpos (rp (lo i F)) (rp (hi i F)))
    rw [step]
    unfold B at p ⊢
    rw [rs] at p ⊢
    linarith only [p,ih _ a,ih _ b]

lemma entropy_product (F G : Finset (Finset n)) (k : ℕ)
    (hjoin : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ G)
    (hmiss : ∀ i : n, k ≤ 4 * (F.filter (fun X => i ∉ X)).card) :
    (k : ℝ) * log (F.card : ℝ) ≤
      3 * (F.card : ℝ) * log (G.card : ℝ) := by
  by_cases e : F = ∅
  · simp [e]
  let s := F.biUnion id
  have sep : ∀ X ∈ F, ∀ Y ∈ F,
      (∀ i ∈ s.toList, i ∈ X ↔ i ∈ Y) → X = Y := by
    intro X hx Y hy h
    ext i
    constructor
    · intro a
      exact (h i (mem_toList.mpr (mem_biUnion.mpr ⟨X,hx,a⟩))).mp a
    · intro a
      exact (h i (mem_toList.mpr (mem_biUnion.mpr ⟨Y,hy,a⟩))).mpr a
  have hm (i : n) : (k : ℝ) ≤ 4*r (lo i F) := by
    unfold r lo
    exact_mod_cast hmiss i
  have x := lower s.toList F F k hm sep
  have y := chain s.toList F F G hjoin
  have p := (rn F).mpr (ne_empty_iff_nonempty.mp e)
  change (k : ℝ)*log (r F) ≤ 3*r F*log (r G)
  apply le_of_mul_le_mul_left _ p
  unfold L at x
  linarith only [x,y]

end Stage3Shunt

variable {F : Finset (Finset n)}

theorem unionClosed_doubleton_sum {a b : n}
    (hu : IsUnionClosed F) (hs : ({a,b} : Finset n) ∈ F) :
    F.card ≤ (F.filter (fun X => a ∈ X)).card +
      (F.filter (fun X => b ∈ X)).card := by
  have h := Stage3Shunt.pair_bound F a b
  rw [Stage3Shunt.closed_defect hu hs,card_empty,Nat.add_zero] at h
  exact h

theorem unionClosed_singleton {a : n}
    (hu : IsUnionClosed F) (hs : ({a} : Finset n) ∈ F) :
    F.card ≤ 2 * (F.filter (fun X => a ∈ X)).card := by
  have hs' : ({a,a} : Finset n) ∈ F := by simpa using hs
  have h := unionClosed_doubleton_sum (a := a) (b := a) hu hs'
  omega

theorem unionClosed_doubleton {a b : n}
    (hu : IsUnionClosed F) (hs : ({a,b} : Finset n) ∈ F) :
    ∃ i ∈ ({a,b} : Finset n),
      F.card ≤ 2 * (F.filter (fun X => i ∈ X)).card := by
  have h := unionClosed_doubleton_sum hu hs
  by_cases ha : F.card ≤ 2 * (F.filter (fun X => a ∈ X)).card
  · exact ⟨a,by simp,ha⟩
  · exact ⟨b,by simp,by omega⟩

theorem unionClosed_dense [Fintype n] [Nonempty n]
    (hu : IsUnionClosed F) (hd : 2 * F.card > 2 ^ Fintype.card n) :
    ∃ i : n, F.card ≤ 2 * (F.filter (fun X => i ∈ X)).card := by
  by_contra hn
  have bad (i : n) :
      2 * (F.filter (fun X => i ∈ X)).card < F.card :=
    lt_of_not_ge (fun h => hn ⟨i,h⟩)
  have cover : ∀ Z : Finset n, Z ∉ F → ∀ i j : n,
      Z.erase i ∈ F → Z.erase j ∈ F → i = j := by
    intro Z hz i j hi hj
    by_contra ne
    have e : Z.erase i ∪ Z.erase j = Z := by
      ext x
      simp only [mem_union,mem_erase]
      grind
    exact hz (e ▸ hu _ hi _ hj)
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  exact (not_le_of_gt hd)
    (Stage3Shunt.walsh_cover F cover (fun j => (bad j).le) ⟨i,bad i⟩)

theorem unionClosed_quarter (hu : IsUnionClosed F)
    (hne : ∃ X ∈ F, X.Nonempty) :
    ∃ i : n, F.card ≤ 4 * (F.filter (fun X => i ∈ X)).card := by
  obtain ⟨X,hX,i,hi⟩ := hne
  by_contra hn
  have bad (j : n) :
      4 * (F.filter (fun Y => j ∈ Y)).card < F.card :=
    lt_of_not_ge (fun h => hn ⟨j,h⟩)
  have large : 1 < F.card := by
    have p : 0 < (F.filter (fun Y => i ∈ Y)).card :=
      card_pos.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩⟩
    have b := bad i
    omega
  have hm (j : n) :
      3 * F.card + 1 ≤ 4 * (F.filter (fun Y => j ∉ Y)).card := by
    have b := bad j
    have p := F.card_filter_add_card_filter_not (fun Y : Finset n => j ∈ Y)
    omega
  have he := Stage3Shunt.entropy_product F F (3*F.card+1) hu hm
  have hl : 0 < log (F.card : ℝ) := log_pos (by exact_mod_cast large)
  have hk : 3 * (F.card : ℝ) < ((3*F.card+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 3*F.card < 3*F.card+1 by omega)
  exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right hk hl)

theorem unionClosed_positive_constant :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ι : Type u) [DecidableEq ι] (B : Finset (Finset ι)),
        IsUnionClosed B → (∃ X ∈ B, X.Nonempty) →
          ∃ i : ι, c * (B.card : ℝ) ≤
            ((B.filter (fun X => i ∈ X)).card : ℝ) := by
  refine ⟨1/4,by norm_num,?_⟩
  intro ι inst B hu hne
  obtain ⟨i,hi⟩ := unionClosed_quarter hu hne
  refine ⟨i,?_⟩
  have hc : (B.card : ℝ) ≤
      4 * ((B.filter (fun X => i ∈ X)).card : ℝ) := by
    exact_mod_cast hi
  linarith only [hc]
