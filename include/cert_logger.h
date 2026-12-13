#pragma once

#include <iosfwd>

namespace weighted {
int generate_v2(int argc, const char *argv[]);
int generate_certificate(std::istream &input, std::ostream &log, std::ostream &diagnostics);
}
