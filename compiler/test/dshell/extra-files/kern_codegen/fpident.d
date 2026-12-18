// Floating point operations with an identity operand are their other operand:
// x * 1, x / 1, x - (+0) and x + (-0) are exactly x for every x. x + (+0) and
// x * 0 are not (-0 + +0 is +0; 0 * inf is NaN), so they stay.

float scale(float x, float k) { return x * k; }
double ratio(double x, double k) { return x / k; }
float shift(float x, float k) { return x - k; }
double offset(double x, double k) { return x + k; }

float ops0_mulOne(float x) { return scale(x, 1.0f); }
double ops0_divOne(double x) { return ratio(x, 1.0); }
float ops0_subZero(float x) { return shift(x, 0.0f); }
double ops0_addNegZero(double x) { return offset(x, -0.0); }
float ops2_oneMul(float x) { return scale(1.0f, x) + 0; }

double addZero(double x) { return offset(x, 0.0); }
float mulZero(float x) { return scale(x, 0.0f); }

void main()
{
    assert(ops0_mulOne(3.5f) == 3.5f);
    assert(ops0_divOne(-2.25) == -2.25);
    assert(ops0_subZero(-0.0f) is -0.0f);
    assert(ops0_addNegZero(-0.0) is -0.0);
    assert(ops2_oneMul(7.0f) == 7.0f);
    assert(addZero(-0.0) is 0.0);
    assert(mulZero(-1.0f) is -0.0f);
    assert(mulZero(float.infinity) != mulZero(float.infinity));
}
