"""Exact checks for the tent construction and Taylor coefficients. No prime estimates."""
from fractions import Fraction as F
def tent(s,z,h):
    return max(0,1-abs(s-z)/h)
def cover(w):
    h=w/2
    lower=[(h,h,F(1))]
    while h>=2:
        h/=2
        lower.extend([(h,h,F(1,2)),(w-h,h,F(1,2))])
    return lower, lower+[(0,h,F(1)),(w,h,F(1))]
def total(s,terms):
    return sum(a*tent(s,z,h) for z,h,a in terms)
def bands(w):
    low,hi=cover(w)
    pts=sorted(set([F(0),w]+[z+s*h for z,h,a in hi for s in (-1,0,1)]))
    for t in pts+[(a+b)/2 for a,b in zip(pts,pts[1:])]:
        assert total(t,low)<=int(0<=t<=w)<=total(t,hi)
    area=lambda terms: sum(h*a for z,h,a in terms)
    assert 1<=w-area(low)==area(hi)-w<2
def slide(z,h):
    atoms=[(F(-7,4),F(1,2)),(F(0),F(1,7)),(F(5,4),F(2,3)),(F(9,2),F(1))]
    direct=sum(a*b*tent(u+v,z,h) for u,a in atoms for v,b in atoms)
    pts=sorted({r+s*h/2 for u,_ in atoms for r in (u,z-u) for s in (-1,1)})
    def avg(r):
        return sum(a for u,a in atoms if abs(u-r)<h/2)/h
    by_windows=sum((b-a)*avg((a+b)/2)*avg(z-(a+b)/2)*h for a,b in zip(pts,pts[1:]))
    assert direct==by_windows
if __name__=="__main__":
    for w in [F(j,7) for j in range(14,151)]+[F(2**k) for k in range(2,17)]:
        bands(w)
    for j in range(-10,11):
        for k in range(1,15):
            slide(F(j,4),F(k,3))
    print('152 covers passed at all knots and interval midpoints; 294 sliding identities passed')


def coefficient(k):
    """Integrate the degree-k coefficient of the product of three geometric series."""
    from math import comb
    ans = F(0)
    for i in range(k+1):
        for j in range(k-i+1):
            # (-z)^i (z-1)^j; the (1-b)^(-1) factor contributes 1
            for r in range(j+1):
                power = i+r+1
                ans += ((-1)**(i+j-r) * comb(j, r)
                        * (F(1,2)**power - (-1)**power) / power)
    return ans


if __name__ == "__main__":
    from math import factorial
    coeff = [coefficient(k) for k in range(4)]
    moments = [c*factorial(k+1) for k,c in enumerate(coeff)]
    expansion = [c/moments[0]*F(3,2)**k for k,c in enumerate(moments)]
    assert coeff == [F(3,2), 0, F(9,4), F(-3,4)]
    assert moments == [F(3,2), 0, F(27,2), -18]
    assert expansion == [1, 0, F(81,4), F(-81,2)]
    print("Integrated coefficients:", *coeff)
    print("After moments:", *moments)
    print("Relative coefficients in 1/L:", *expansion)
