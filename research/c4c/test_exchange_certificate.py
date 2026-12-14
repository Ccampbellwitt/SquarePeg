"""Regression tests for exact certificate checker, using rounded polar samples."""
import unittest
from math import cos, sin, pi, isqrt
from exchange_certificate import certificates, verify_path


def sample(n, shape):
    def point(t):
        if shape == 'ellipse': return 2*cos(t), sin(t)
        r=1+(.3*cos(3*t) if shape=='star' else .45*cos(5*t) if shape=='lobes' else 0)
        return r*cos(t),r*sin(t)
    p=[tuple(round(100000*v) for v in point(2*pi*i/n)) for i in range(n)]
    a=max(isqrt((x-u)**2+(y-v)**2)+1 for (x,y),(u,v) in zip(p,p[1:]+p[:1]))
    return p,a


class ExchangeTests(unittest.TestCase):
    def test_three_lobe(self):
        p,a=sample(64,'star'); r=certificates(p,a)
        self.assertTrue(r['reject'])
        for name,sign in [('exterior_exchange',-1),('interior_exchange',1)]:
            self.assertTrue(verify_path(p,a,r[name],sign))
            self.assertFalse(verify_path(p,a,r[name][:-1],sign))
        rev=p[:1]+p[:0:-1]
        self.assertTrue(certificates(rev,a,-1)['reject'])

    def test_ellipse(self):
        p,a=sample(64,'ellipse'); r=certificates(p,a)
        self.assertFalse(r['reject'])
        self.assertTrue(verify_path(p,a,r['interior_exchange'],1))

    def test_circle_is_inconclusive(self):
        p,a=sample(64,'circle'); r=certificates(p,a)
        self.assertFalse(r['reject'])
        self.assertIsNone(r['exterior_exchange']); self.assertIsNone(r['interior_exchange'])

    def test_rational_inputs(self):
        p=[('0','0'),('1/2','-1/2'),('1','0'),('1/2','1/2')]
        self.assertFalse(certificates(p,'3/4')['reject'])

if __name__ == '__main__': unittest.main()
