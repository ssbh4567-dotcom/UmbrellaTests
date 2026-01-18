#' Asymptotic max Test for Unimodal (Umbrella) Alternatives
#'
#' Implements the asymptotic max test for testing equality of means
#' against unimodal (umbrella-shaped) alternatives in a heteroscedastic
#' one-way ANOVA model. The test is based on the maximum of standardized
#' adjacent mean differences, with the peak either supplied or estimated
#' via isotonic regression.
#'
#' @export
#'
#' @param sample_data A list of numeric vectors, where each element
#'   corresponds to observations from one group.
#' @param significance_level A numeric value between 0 and 1 specifying
#'   the significance level of the test (e.g., \code{0.05}).
#' @param h Integer specifying the known peak location. If \code{NULL},
#'   the peak is estimated from the data.
#' @param seed Optional integer seed for reproducibility.
#'
#' @return A list containing:
#' \itemize{
#'   \item \code{peak_type}: Whether the peak is \code{"Known"} or \code{"Estimated"}
#'   \item \code{peak_location}: The location of the unimodal peak
#'   \item \code{AsyUmax_test_statistic}: Observed AsyUmax test statistic
#'   \item \code{critical_value}: Asymptotic or bootstrap critical value
#'   \item \code{decision}: Test decision at the given significance level
#' }
#'
#' @details
#' The hypotheses are defined as
#' \deqn{
#' H_0: \mu_1 = \mu_2 = \cdots = \mu_k
#' \quad \text{versus} \quad
#' H_1: \mu_1 \le \cdots \le \mu_h \ge \cdots \ge \mu_k,
#' }
#' with at least one strict inequality under the alternative.
#'
#' The Umax test statistic is defined as
#' \deqn{
#' U_{\max} =
#' \max \left\{
#' \max_{2 \le i \le h}
#' \frac{\bar X_i - \bar X_{i-1}}
#' {\sqrt{S_i^2/n_i + S_{i-1}^2/n_{i-1}}},
#' \;
#' \max_{h+1 \le i \le k}
#' \frac{\bar X_{i-1} - \bar X_i}
#' {\sqrt{S_i^2/n_i + S_{i-1}^2/n_{i-1}}}
#' \right\}.
#' }
#'
#' When the peak location is unknown, it is estimated by minimizing a
#' weighted least squares criterion under unimodality constraints using
#' an iterative isotonic regression procedure.
#'
#' If the peak is estimated, the critical value is obtained using a
#' parametric bootstrap based under the null
#' hypothesis. If the peak is supplied, the critical value is obtained
#' from the asymptotic distribution of a Gaussian vector with a
#' tridiagonal covariance structure depending on group variances and
#' sample proportions.
#'
#' @importFrom stats rnorm var quantile
#' @importFrom MASS mvrnorm
#' @importFrom Iso pava
#'
#' @author Subha Halder
#'
#' @examples
#' set.seed(123)
#' x1 <- rnorm(20, 0.0, 1)
#' x2 <- rnorm(22, 0.8, 1.5)
#' x3 <- rnorm(25, 1.5, 2)
#' x4 <- rnorm(30, 0.9, 1.8)
#' x5 <- rnorm(28, 0.2, 2.5)
#'
#' AsyUmax(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#'
#' \donttest{
#' AsyUmax(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' }
AsyUmax <- function(sample_data, significance_level, h = NULL, seed = NULL) {
  R_MLE <- function(X, n) {
    X1 <- X[-1]
    n1 <- n[-1]
    sorted_indices <- order(X1)
    X1_sorted <- X1[sorted_indices]
    n1_sorted <- n1[sorted_indices]
    if (length(X)==2){
      if (all(X1 < X[1])){
        new_X <- c((X[1]*n[1]+X[2]*n[2])/sum(n),(X[1]*n[1]+X[2]*n[2])/sum(n))
      }
      else{
        new_X <- X
      }
      return(new_X)
    }
    else {
      A <- numeric(length(X1_sorted))
      for (j in 2:length(X)) {
        A[j-1] <- (n[1] * X[1] + sum(n1_sorted[1:(j - 1)] * X1_sorted[1:(j - 1)])) /
          (n[1] + sum(n1_sorted[1:(j - 1)]))
      }
      if (all(X1 >= X[1])) {
        new_X <- X
      } else if (A[length(X)-2] >= X1_sorted[length(X)-1]) {
        X <- rep(A[length(X)-1], length(X))
        new_X <- X
      } else {
        comparisons <- logical(length(X1_sorted) - 1)
        comparisons1 <- logical(length(X1_sorted) - 1)
        stored_values <- numeric(0)
        for (k in 1:(length(X1_sorted) - 1)) {
          comparisons[k] <- A[k] < X1_sorted[k + 1]
          if(comparisons1[k] <- A[k] < X1_sorted[k + 1]) {
            for (s in 1:k) {
              stored_values[s] <- X1_sorted[s]
            }
            break
          }
        }
        selected_A_values <- A[comparisons]
        X[1] <- selected_A_values[1]
        for (l in 2:length(X)) {
          if (X[l] %in% stored_values) {
            X[l] <- selected_A_values[1]
          }
        }
        new_X <- X
      }
      return(new_X)
    }
  }
  unimodal <- function(X, w, lmode) {
    if(lmode==length(X)){
      new_X <- pava(X,w)
    } else if (lmode==1){
      new_X <- -(pava(-X,w))
    } else{
      X1 <- X[1:(lmode-1)]
      X2 <- X[(lmode+1):length(X)]
      w1 <- w[1:(lmode-1)]
      w2 <- w[(lmode+1):length(X)]
      newX1 <- pava(X1,w1)
      newX2 <- -(pava(-X2,w2))
      Y <- c(X[lmode],newX1,newX2)
      w_new<- c(w[lmode],w1,w2)
      v <- -(R_MLE(-Y,w_new))
      max_v <- v[-1]
      new_X1 <- max_v[1:length(X1)]
      new_X2 <- max_v[(length(X1)+1):length(max_v)]
      new_X <- c(new_X1,v[1],new_X2)
    }
    return(new_X)
  }
  unimod_peak <- function(sample_data_list) {
    n <- sapply(sample_data_list, length)
    mu0 <- sapply(sample_data_list, mean)
    var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - mu0[i])^2) / n[i])
    w0 <- n / var0
    Uni_star <- list()
    res <- numeric()
    for (p in 1:length(mu0)) {
      repeat {
        new_mu0 <- unimodal(X = sapply(sample_data_list, mean), w = w0, lmode = p)
        new_var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - new_mu0[i])^2) / n[i])
        new_w0 <- n / new_var0
        if (max(abs(new_mu0 - mu0)) <= 0.0000001) {
          break  # Exit the loop if the difference is less than epsilon
        }
        w0 <- new_w0
        mu0 <- new_mu0
        var0 <- new_var0
      }
      Uni_star[[p]] <- new_mu0
      res[p] <- sum(new_w0*(sapply(sample_data_list, mean)-Uni_star[[p]])^2)
    }
    return(which.min(res))
  }
  compute_D_value_max <- function(sample_data, h) {
    num_datasets <- length(sample_data)
    means <- sapply(sample_data, mean)
    vars  <- sapply(sample_data, var)
    ns    <- sapply(sample_data, length)
    if (h == 1) {
      U_vals <- sapply(1:(num_datasets - 1), function(i) {
        (means[i] - means[i + 1]) /
          sqrt(vars[i] / ns[i] + vars[i + 1] / ns[i + 1])
      })
      return(max(U_vals))
    }
    if (h == num_datasets) {
      U_vals <- sapply(1:(num_datasets - 1), function(i) {
        (means[i + 1] - means[i]) /
          sqrt(vars[i + 1] / ns[i + 1] + vars[i] / ns[i])
      })
      return(max(U_vals))
    }
    inc_vals <- sapply(2:h, function(i) {
      (means[i] - means[i - 1]) /
        sqrt(vars[i] / ns[i] + vars[i - 1] / ns[i - 1])
    })
    dec_vals <- sapply((h + 1):num_datasets, function(i) {
      (-means[i] + means[i - 1]) /
        sqrt(vars[i] / ns[i] + vars[i - 1] / ns[i - 1])
    })

    return(max(c(inc_vals, dec_vals)))
  }
  peak_supplied <- !is.null(h)

  if (!is.null(seed)) set.seed(seed)
  sample_data <- lapply(sample_data, function(x) x[!is.na(x)])
  num_samples = 10000
  num_datasets <- length(sample_data)
  if (num_datasets < 3)
    stop("At least 3 groups required")
  n <- sapply(sample_data, length)
  proportions <- n / sum(n)
  var_data <- sapply(1:num_datasets, function(j) var(sample_data[[j]]))

  if (is.null(h)) {
    h <- unimod_peak(sample_data)
    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Estimated h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    }
    D_star_max <- numeric(num_samples)
    for (i in 1:num_samples) {
      bootstrap_samples <- lapply(sample_data, function(x)
        rnorm(length(x), mean = 0, sd = sqrt(var(x))))
      h_boot <- unimod_peak(bootstrap_samples)
      D_star_max[i] <- compute_D_value_max(bootstrap_samples, h_boot)
    }

    quantile_value <- quantile(D_star_max, probs = 1 - significance_level)
    AsyUmax <- compute_D_value_max(sample_data, h)

  } else {

    s <- num_datasets - 1
    b_sq <- numeric(s)
    for (p in 1:s) {
      b_sq[p] <- proportions[p] * var_data[p+1] +
        proportions[p+1] * var_data[p]
    }

    B <- diag(sqrt(b_sq))
    diag_elements <- b_sq

    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Supplied h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    }
    else {

      upper_diag <- numeric(s - 1)
      lower_diag <- numeric(s - 1)

      if (num_datasets == 3) {
        upper_diag[h - 1] <- sqrt(proportions[h - 1] * proportions[h + 1]) *
          var_data[h]
        lower_diag[h - 1] <- upper_diag[h - 1]

      } else if (num_datasets == 4) {
        if (h == 2) {
          upper_diag[1] <- sqrt(proportions[1] * proportions[3]) * var_data[2]
          lower_diag[1] <- upper_diag[1]
          upper_diag[2] <- -sqrt(proportions[2] * proportions[4]) * var_data[3]
          lower_diag[2] <- upper_diag[2]
        } else {
          upper_diag[1] <- -sqrt(proportions[1] * proportions[3]) * var_data[2]
          lower_diag[1] <- upper_diag[1]
          upper_diag[2] <-  sqrt(proportions[2] * proportions[4]) * var_data[3]
          lower_diag[2] <- upper_diag[2]
        }

      } else {
        if (h == 2) {
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in (h+1):(num_datasets-1)) {
            upper_diag[i-1] <- -sqrt(proportions[i-1] * proportions[i+1]) *
              var_data[i]
            lower_diag[i-1] <- upper_diag[i-1]
          }

        } else if (h == num_datasets - 1) {
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in 1:(num_datasets-3)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }

        } else {
          for (i in 1:(h-2)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in h:(num_datasets-2)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }
        }
      }

      tridiag_matrix <- matrix(0, s, s)
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix)] <- diag_elements
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix) - 1] <- upper_diag
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix) + 1] <- lower_diag
    }

    D <- solve(B) %*% tridiag_matrix %*% solve(B)

    D_star_amax_values <- numeric(num_samples)
    for (k in 1:num_samples) {
      bootstrap_s <- MASS::mvrnorm(mu = rep(0, s), Sigma = D)
      D_star_amax_values[k] <- max(bootstrap_s)
    }

    quantile_value <- quantile(D_star_amax_values,
                               probs = 1 - significance_level)

    if (h == 1) {
      AsyUmax <- max(sapply(1:(num_datasets-1), function(i)
        (mean(sample_data[[i]]) - mean(sample_data[[i+1]])) /
          sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                 var(sample_data[[i+1]])/length(sample_data[[i+1]]))
      ))

    } else if (h == num_datasets) {
      AsyUmax <- max(sapply(1:(num_datasets-1), function(i)
        (mean(sample_data[[i+1]]) - mean(sample_data[[i]])) /
          sqrt(var(sample_data[[i+1]])/length(sample_data[[i+1]]) +
                 var(sample_data[[i]])/length(sample_data[[i]]))
      ))

    } else {
      AsyUmax <- max(c(
        sapply(2:h, function(i)
          (mean(sample_data[[i]]) - mean(sample_data[[i-1]])) /
            sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                   var(sample_data[[i-1]])/length(sample_data[[i-1]]))
        ),
        sapply((h+1):num_datasets, function(i)
          (-mean(sample_data[[i]]) + mean(sample_data[[i-1]])) /
            sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                   var(sample_data[[i-1]])/length(sample_data[[i-1]]))
        )
      ))
    }
  }

  decision <- ifelse(AsyUmax > quantile_value,
                     "Reject null hypothesis",
                     "Do not reject null hypothesis")

  return(list(
    peak_type     = ifelse(peak_supplied, "Known", "Estimated"),
    peak_location = h,
    AsyUmax_test_statistic = AsyUmax,
    critical_value = quantile_value,
    decision = decision
  ))
}

#' Asymptotic Mean-Based Test for Unimodal (Umbrella) Alternatives
#'
#' Implements an asymptotic mean-based test for testing equality of means
#' against unimodal (umbrella-shaped) alternatives in a heteroscedastic
#' one-way ANOVA model. The test statistic is defined as the mean of
#' standardized adjacent mean differences, with the unimodal peak either
#' supplied or estimated from the data.
#'
#' @export
#'
#' @param sample_data A list of numeric vectors, where each element
#'   corresponds to observations from one group.
#' @param significance_level A numeric value between 0 and 1 specifying
#'   the significance level of the test (e.g., \code{0.05}).
#' @param h Integer specifying the known peak location. If \code{NULL},
#'   the peak location is estimated from the data under unimodality
#'   constraints.
#' @param seed Optional integer seed for reproducibility.
#'
#' @return A list containing:
#' \itemize{
#'   \item \code{peak_type}: Whether the peak is \code{"Known"} or \code{"Estimated"}
#'   \item \code{peak_location}: The unimodal peak location
#'   \item \code{T1_test_statistic}: Observed value of the T1 test statistic
#'   \item \code{critical_value}: Critical value at the given significance level
#'   \item \code{decision}: Test decision
#' }
#'
#' @details
#' The hypotheses are defined as
#' \deqn{
#' H_0: \mu_1 = \mu_2 = \cdots = \mu_k
#' \quad \text{versus} \quad
#' H_1: \mu_1 \le \cdots \le \mu_h \ge \cdots \ge \mu_k,
#' }
#' with at least one strict inequality under the alternative.
#'
#' The T1 test statistic is defined as
#' \deqn{
#' T_1 = \frac{1}{k-1}
#' \left(
#' \sum_{i=2}^{h}
#' \frac{\bar X_i - \bar X_{i-1}}
#' {\sqrt{S_i^2/n_i + S_{i-1}^2/n_{i-1}}}
#' +
#' \sum_{i=h+1}^{k}
#' \frac{\bar X_{i-1} - \bar X_i}
#' {\sqrt{S_i^2/n_i + S_{i-1}^2/n_{i-1}}}
#' \right).
#' }
#'
#' When the peak location is unknown, it is estimated by minimizing a
#' weighted least squares criterion under unimodality constraints using
#' an iterative isotonic regression procedure.
#'
#' If the peak is estimated, the critical value is obtained using a
#' parametric bootstrap based under the null
#' hypothesis. If the peak is supplied, the critical value is obtained
#' from the asymptotic distribution of a Gaussian vector with a
#' tridiagonal covariance structure depending on group variances and
#' sample proportions.
#'
#' @importFrom stats rnorm var quantile
#' @importFrom MASS mvrnorm
#' @importFrom Iso pava
#' @author Subha Halder
#'
#' @examples
#' set.seed(123)
#' x1 <- rnorm(20, 0.0, 1)
#' x2 <- rnorm(22, 0.8, 1.5)
#' x3 <- rnorm(25, 1.5, 2)
#' x4 <- rnorm(30, 0.9, 1.8)
#' x5 <- rnorm(28, 0.2, 2.5)
#'
#' T1(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#'
#' \donttest{
#' T1(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' }

T1 <- function(sample_data, significance_level, h = NULL, seed = NULL) {
  R_MLE <- function(X, n) {
    X1 <- X[-1]
    n1 <- n[-1]
    sorted_indices <- order(X1)
    X1_sorted <- X1[sorted_indices]
    n1_sorted <- n1[sorted_indices]
    if (length(X)==2){
      if (all(X1 < X[1])){
        new_X <- c((X[1]*n[1]+X[2]*n[2])/sum(n),(X[1]*n[1]+X[2]*n[2])/sum(n))
      }
      else{
        new_X <- X
      }
      return(new_X)
    }
    else {
      A <- numeric(length(X1_sorted))
      for (j in 2:length(X)) {
        A[j-1] <- (n[1] * X[1] + sum(n1_sorted[1:(j - 1)] * X1_sorted[1:(j - 1)])) /
          (n[1] + sum(n1_sorted[1:(j - 1)]))
      }
      if (all(X1 >= X[1])) {
        new_X <- X
      } else if (A[length(X)-2] >= X1_sorted[length(X)-1]) {
        X <- rep(A[length(X)-1], length(X))
        new_X <- X
      } else {
        comparisons <- logical(length(X1_sorted) - 1)
        comparisons1 <- logical(length(X1_sorted) - 1)
        stored_values <- numeric(0)
        for (k in 1:(length(X1_sorted) - 1)) {
          comparisons[k] <- A[k] < X1_sorted[k + 1]
          if(comparisons1[k] <- A[k] < X1_sorted[k + 1]) {
            for (s in 1:k) {
              stored_values[s] <- X1_sorted[s]
            }
            break
          }
        }
        selected_A_values <- A[comparisons]
        X[1] <- selected_A_values[1]
        for (l in 2:length(X)) {
          if (X[l] %in% stored_values) {
            X[l] <- selected_A_values[1]
          }
        }
        new_X <- X
      }
      return(new_X)
    }
  }
  unimodal <- function(X, w, lmode) {
    if(lmode==length(X)){
      new_X <- pava(X,w)
    } else if (lmode==1){
      new_X <- -(pava(-X,w))
    } else{
      X1 <- X[1:(lmode-1)]
      X2 <- X[(lmode+1):length(X)]
      w1 <- w[1:(lmode-1)]
      w2 <- w[(lmode+1):length(X)]
      newX1 <- pava(X1,w1)
      newX2 <- -(pava(-X2,w2))
      Y <- c(X[lmode],newX1,newX2)
      w_new<- c(w[lmode],w1,w2)
      v <- -(R_MLE(-Y,w_new))
      max_v <- v[-1]
      new_X1 <- max_v[1:length(X1)]
      new_X2 <- max_v[(length(X1)+1):length(max_v)]
      new_X <- c(new_X1,v[1],new_X2)
    }
    return(new_X)
  }
  unimod_peak <- function(sample_data_list) {
    n <- sapply(sample_data_list, length)
    mu0 <- sapply(sample_data_list, mean)
    var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - mu0[i])^2) / n[i])
    w0 <- n / var0
    Uni_star <- list()
    res <- numeric()
    for (p in 1:length(mu0)) {
      repeat {
        new_mu0 <- unimodal(X = sapply(sample_data_list, mean), w = w0, lmode = p)
        new_var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - new_mu0[i])^2) / n[i])
        new_w0 <- n / new_var0
        if (max(abs(new_mu0 - mu0)) <= 0.0000001) {
          break  # Exit the loop if the difference is less than epsilon
        }
        w0 <- new_w0
        mu0 <- new_mu0
        var0 <- new_var0
      }
      Uni_star[[p]] <- new_mu0
      res[p] <- sum(new_w0*(sapply(sample_data_list, mean)-Uni_star[[p]])^2)
    }
    return(which.min(res))
  }
  compute_D_value_mean <- function(sample_data, h) {
    num_datasets <- length(sample_data)
    means <- sapply(sample_data, mean)
    vars  <- sapply(sample_data, var)
    ns    <- sapply(sample_data, length)
    if (h == 1) {
      U_vals <- sapply(1:(num_datasets - 1), function(i) {
        (means[i] - means[i + 1]) /
          sqrt(vars[i] / ns[i] + vars[i + 1] / ns[i + 1])
      })
      return(mean(U_vals))
    }
    if (h == num_datasets) {
      U_vals <- sapply(1:(num_datasets - 1), function(i) {
        (means[i + 1] - means[i]) /
          sqrt(vars[i + 1] / ns[i + 1] + vars[i] / ns[i])
      })
      return(mean(U_vals))
    }
    inc_vals <- sapply(2:h, function(i) {
      (means[i] - means[i - 1]) /
        sqrt(vars[i] / ns[i] + vars[i - 1] / ns[i - 1])
    })
    dec_vals <- sapply((h + 1):num_datasets, function(i) {
      (-means[i] + means[i - 1]) /
        sqrt(vars[i] / ns[i] + vars[i - 1] / ns[i - 1])
    })

    return(mean(c(inc_vals, dec_vals)))
  }

  peak_supplied <- !is.null(h)

  if (!is.null(seed)) set.seed(seed)
  sample_data <- lapply(sample_data, function(x) x[!is.na(x)])
  num_samples = 10000
  num_datasets <- length(sample_data)
  if (num_datasets < 3)
    stop("At least 3 groups required")
  n <- sapply(sample_data, length)
  proportions <- n / sum(n)
  var_data <- sapply(1:num_datasets, function(j) var(sample_data[[j]]))

  if (is.null(h)) {
    h <- unimod_peak(sample_data)
    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Estimated h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    }
    D_star_mean <- numeric(num_samples)
    for (i in 1:num_samples) {
      bootstrap_samples <- lapply(sample_data, function(x)
        rnorm(length(x), mean = 0, sd = sqrt(var(x))))
      h_boot <- unimod_peak(bootstrap_samples)
      D_star_mean[i] <- compute_D_value_mean(bootstrap_samples, h_boot)
    }

    quantile_value <- quantile(D_star_mean, probs = 1 - significance_level)
    T1 <- compute_D_value_mean(sample_data, h)

  } else {

    s <- num_datasets - 1
    b_sq <- numeric(s)
    for (p in 1:s) {
      b_sq[p] <- proportions[p] * var_data[p+1] +
        proportions[p+1] * var_data[p]
    }

    B <- diag(sqrt(b_sq))
    diag_elements <- b_sq

    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Supplied h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    } else {

      upper_diag <- numeric(s - 1)
      lower_diag <- numeric(s - 1)

      if (num_datasets == 3) {
        upper_diag[h - 1] <- sqrt(proportions[h - 1] * proportions[h + 1]) *
          var_data[h]
        lower_diag[h - 1] <- upper_diag[h - 1]

      } else if (num_datasets == 4) {
        if (h == 2) {
          upper_diag[1] <- sqrt(proportions[1] * proportions[3]) * var_data[2]
          lower_diag[1] <- upper_diag[1]
          upper_diag[2] <- -sqrt(proportions[2] * proportions[4]) * var_data[3]
          lower_diag[2] <- upper_diag[2]
        } else {
          upper_diag[1] <- -sqrt(proportions[1] * proportions[3]) * var_data[2]
          lower_diag[1] <- upper_diag[1]
          upper_diag[2] <-  sqrt(proportions[2] * proportions[4]) * var_data[3]
          lower_diag[2] <- upper_diag[2]
        }

      } else {
        if (h == 2) {
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in (h+1):(num_datasets-1)) {
            upper_diag[i-1] <- -sqrt(proportions[i-1] * proportions[i+1]) *
              var_data[i]
            lower_diag[i-1] <- upper_diag[i-1]
          }

        } else if (h == num_datasets - 1) {
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in 1:(num_datasets-3)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }

        } else {
          for (i in 1:(h-2)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }
          upper_diag[h-1] <- sqrt(proportions[h-1] * proportions[h+1]) * var_data[h]
          lower_diag[h-1] <- upper_diag[h-1]
          for (i in h:(num_datasets-2)) {
            upper_diag[i] <- -sqrt(proportions[i] * proportions[i+2]) *
              var_data[i+1]
            lower_diag[i] <- upper_diag[i]
          }
        }
      }

      tridiag_matrix <- matrix(0, s, s)
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix)] <- diag_elements
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix) - 1] <- upper_diag
      tridiag_matrix[row(tridiag_matrix) == col(tridiag_matrix) + 1] <- lower_diag
    }

    D <- solve(B) %*% tridiag_matrix %*% solve(B)

    D_star_amean_values <- numeric(num_samples)
    for (k in 1:num_samples) {
      bootstrap_s <- MASS::mvrnorm(mu = rep(0, s), Sigma = D)
      D_star_amean_values[k] <- mean(bootstrap_s)
    }

    quantile_value <- quantile(D_star_amean_values,
                               probs = 1 - significance_level)

    if (h == 1) {
      T1 <- mean(sapply(1:(num_datasets-1), function(i)
        (mean(sample_data[[i]]) - mean(sample_data[[i+1]])) /
          sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                 var(sample_data[[i+1]])/length(sample_data[[i+1]]))
      ))

    } else if (h == num_datasets) {
      T1 <- mean(sapply(1:(num_datasets-1), function(i)
        (mean(sample_data[[i+1]]) - mean(sample_data[[i]])) /
          sqrt(var(sample_data[[i+1]])/length(sample_data[[i+1]]) +
                 var(sample_data[[i]])/length(sample_data[[i]]))
      ))

    } else {
      T1 <- mean(c(
        sapply(2:h, function(i)
          (mean(sample_data[[i]]) - mean(sample_data[[i-1]])) /
            sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                   var(sample_data[[i-1]])/length(sample_data[[i-1]]))
        ),
        sapply((h+1):num_datasets, function(i)
          (-mean(sample_data[[i]]) + mean(sample_data[[i-1]])) /
            sqrt(var(sample_data[[i]])/length(sample_data[[i]]) +
                   var(sample_data[[i-1]])/length(sample_data[[i-1]]))
        )
      ))
    }
  }

  decision <- ifelse(T1 > quantile_value,
                     "Reject null hypothesis",
                     "Do not reject null hypothesis")

  return(list(
    peak_type     = ifelse(peak_supplied, "Known", "Estimated"),
    peak_location = h,
    T1_test_statistic = T1,
    critical_value = quantile_value,
    decision = decision
  ))
}


#' Asymptotic Max-End Test for Unimodal (Umbrella) Alternatives
#'
#' Implements an asymptotic max-type test for testing equality of means
#' against unimodal (umbrella-shaped) alternatives in a heteroscedastic
#' one-way ANOVA model. The test statistic is defined as the maximum of
#' standardized mean differences between the peak group and the two
#' extreme groups.
#'
#' @export
#'
#' @param sample_data A list of numeric vectors, where each element
#'   corresponds to observations from one group.
#' @param significance_level A numeric value between 0 and 1 specifying
#'   the significance level of the test (e.g., \code{0.05}).
#' @param h Integer specifying the known peak location. If \code{NULL},
#'   the peak location is estimated from the data under unimodality
#'   constraints.
#' @param seed Optional integer seed for reproducibility.
#'
#' @return A list containing:
#' \itemize{
#'   \item \code{peak_type}: Whether the peak is \code{"Known"} or \code{"Estimated"}
#'   \item \code{peak_location}: The unimodal peak location
#'   \item \code{T2_test_statistic}: Observed value of the T2 test statistic
#'   \item \code{critical_value}: Critical value at the given significance level
#'   \item \code{decision}: Test decision
#' }
#'
#' @details
#' The hypotheses are defined as
#' \deqn{
#' H_0: \mu_1 = \mu_2 = \cdots = \mu_k
#' \quad \text{versus} \quad
#' H_1: \mu_1 \le \cdots \le \mu_h \ge \cdots \ge \mu_k,
#' }
#' with at least one strict inequality under the alternative.
#'
#' The T2 test statistic is defined as
#' \deqn{
#' T_2 =
#' \max \left\{
#' \frac{\bar X_h - \bar X_1}
#' {\sqrt{S_h^2/n_h + S_1^2/n_1}},
#' \;
#' \frac{\bar X_h - \bar X_k}
#' {\sqrt{S_h^2/n_h + S_k^2/n_k}}
#' \right\}.
#' }
#'
#' When the peak location is unknown, it is estimated by minimizing a
#' weighted least squares criterion under unimodality constraints using
#' an iterative isotonic regression procedure.
#'
#' If the peak is estimated, the critical value is obtained using a
#' parametric bootstrap based under the null
#' hypothesis. If the peak is supplied, the critical value is obtained
#' from the asymptotic distribution of the maximum of a standardized
#' bivariate Gaussian vector with covariance structure depending on
#' group variances and sample proportions.
#'
#' @importFrom stats rnorm var quantile
#' @importFrom MASS mvrnorm
#' @importFrom Iso pava
#' @author Subha Halder
#'
#' @examples
#' set.seed(123)
#' x1 <- rnorm(20, 0.0, 1)
#' x2 <- rnorm(22, 0.8, 1.5)
#' x3 <- rnorm(25, 1.5, 2)
#' x4 <- rnorm(30, 0.9, 1.8)
#' x5 <- rnorm(28, 0.2, 2.5)
#'
#' T2(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#'
#' \donttest{
#' T2(
#'   sample_data = list(x1, x2, x3, x4, x5),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' }

T2 <- function(sample_data, significance_level, h = NULL, seed = NULL) {
  R_MLE <- function(X, n) {
    X1 <- X[-1]
    n1 <- n[-1]
    sorted_indices <- order(X1)
    X1_sorted <- X1[sorted_indices]
    n1_sorted <- n1[sorted_indices]
    if (length(X)==2){
      if (all(X1 < X[1])){
        new_X <- c((X[1]*n[1]+X[2]*n[2])/sum(n),(X[1]*n[1]+X[2]*n[2])/sum(n))
      }
      else{
        new_X <- X
      }
      return(new_X)
    }
    else {
      A <- numeric(length(X1_sorted))
      for (j in 2:length(X)) {
        A[j-1] <- (n[1] * X[1] + sum(n1_sorted[1:(j - 1)] * X1_sorted[1:(j - 1)])) /
          (n[1] + sum(n1_sorted[1:(j - 1)]))
      }
      if (all(X1 >= X[1])) {
        new_X <- X
      } else if (A[length(X)-2] >= X1_sorted[length(X)-1]) {
        X <- rep(A[length(X)-1], length(X))
        new_X <- X
      } else {
        comparisons <- logical(length(X1_sorted) - 1)
        comparisons1 <- logical(length(X1_sorted) - 1)
        stored_values <- numeric(0)
        for (k in 1:(length(X1_sorted) - 1)) {
          comparisons[k] <- A[k] < X1_sorted[k + 1]
          if(comparisons1[k] <- A[k] < X1_sorted[k + 1]) {
            for (s in 1:k) {
              stored_values[s] <- X1_sorted[s]
            }
            break
          }
        }
        selected_A_values <- A[comparisons]
        X[1] <- selected_A_values[1]
        for (l in 2:length(X)) {
          if (X[l] %in% stored_values) {
            X[l] <- selected_A_values[1]
          }
        }
        new_X <- X
      }
      return(new_X)
    }
  }
  unimodal <- function(X, w, lmode) {
    if(lmode==length(X)){
      new_X <- pava(X,w)
    } else if (lmode==1){
      new_X <- -(pava(-X,w))
    } else{
      X1 <- X[1:(lmode-1)]
      X2 <- X[(lmode+1):length(X)]
      w1 <- w[1:(lmode-1)]
      w2 <- w[(lmode+1):length(X)]
      newX1 <- pava(X1,w1)
      newX2 <- -(pava(-X2,w2))
      Y <- c(X[lmode],newX1,newX2)
      w_new<- c(w[lmode],w1,w2)
      v <- -(R_MLE(-Y,w_new))
      max_v <- v[-1]
      new_X1 <- max_v[1:length(X1)]
      new_X2 <- max_v[(length(X1)+1):length(max_v)]
      new_X <- c(new_X1,v[1],new_X2)
    }
    return(new_X)
  }
  unimod_peak <- function(sample_data_list) {
    n <- sapply(sample_data_list, length)
    mu0 <- sapply(sample_data_list, mean)
    var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - mu0[i])^2) / n[i])
    w0 <- n / var0
    Uni_star <- list()
    res <- numeric()
    for (p in 1:length(mu0)) {
      repeat {
        new_mu0 <- unimodal(X = sapply(sample_data_list, mean), w = w0, lmode = p)
        new_var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - new_mu0[i])^2) / n[i])
        new_w0 <- n / new_var0
        if (max(abs(new_mu0 - mu0)) <= 0.0000001) {
          break  # Exit the loop if the difference is less than epsilon
        }
        w0 <- new_w0
        mu0 <- new_mu0
        var0 <- new_var0
      }
      Uni_star[[p]] <- new_mu0
      res[p] <- sum(new_w0*(sapply(sample_data_list, mean)-Uni_star[[p]])^2)
    }
    return(which.min(res))
  }
  compute_D_value_T2 <- function(sample_data, h) {
    num_datasets <- length(sample_data)
    means <- sapply(sample_data, mean)
    vars  <- sapply(sample_data, var)
    ns    <- sapply(sample_data, length)
    if (h == 1) {
      U_vals <- (means[1] - means[num_datasets]) /
        sqrt(vars[1] / ns[1] + vars[num_datasets] / ns[num_datasets])
      return(U_vals)
    }
    if (h == num_datasets) {
      U_vals <- (-means[1] + means[num_datasets]) /
        sqrt(vars[1] / ns[1] + vars[num_datasets] / ns[num_datasets])
      return(U_vals)
    }
    U_vals <- max(((means[h] - means[1]) /
                     sqrt(vars[h] / ns[h] + vars[1] / ns[1])), ((means[h] - means[num_datasets]) /
                                                                  sqrt(vars[h] / ns[h] + vars[num_datasets] / ns[num_datasets])))
    return(U_vals)
  }
  peak_supplied <- !is.null(h)
  if (!is.null(seed)) set.seed(seed)
  sample_data <- lapply(sample_data, function(x) x[!is.na(x)])
  num_samples = 10000
  num_datasets <- length(sample_data)
  if (num_datasets < 3)
    stop("At least 3 groups required")
  n <- sapply(sample_data, length)
  proportions <- n / sum(n)
  var_data <- sapply(sample_data, var)

  if (is.null(h)) {
    h <- unimod_peak(sample_data)
    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Estimated h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    }
    D_star_max <- numeric(num_samples)
    for (i in 1:num_samples) {
      bootstrap_samples <- lapply(sample_data, function(x)
        rnorm(length(x), mean = 0, sd = sqrt(var(x))))
      h_boot <- unimod_peak(bootstrap_samples)
      D_star_max[i] <- compute_D_value_T2(bootstrap_samples, h_boot)
    }

    critical_value <- quantile(D_star_max, probs = 1 - significance_level)
    Dm_value <- compute_D_value_T2(sample_data, h)

  } else{
    if (h == 1 || h == num_datasets) {
      stop(paste0(
        "Supplied h = ", h,
        " is outside valid range. Valid range is 2 <= h <= ",
        num_datasets - 1
      ))
    } else {
      var_need  <- c(var_data[1], var_data[h], var_data[num_datasets])
      prop_need <- c(proportions[1], proportions[h], proportions[num_datasets])

      m1 <- (var_need[1] * prop_need[2] +
               var_need[2] * prop_need[1])

      m3 <- (var_need[3] * prop_need[2] +
               var_need[2] * prop_need[3])

      m2 <- sqrt(prop_need[1] * prop_need[3]) * var_need[2]

      cov_mat <- matrix(
        c(m1, m2,
          m2, m3),
        nrow = 2, byrow = TRUE
      )

      B <- diag(c(sqrt(m1), sqrt(m3)))
      D <- solve(B) %*% cov_mat %*% solve(B)


      T_star_amax_values <- numeric(num_samples)

      for (k in 1:num_samples) {
        bootstrap_s <- MASS::mvrnorm(mu = rep(0, 2), Sigma = D)
        T_star_amax_values[k] <- max(bootstrap_s)
      }

      critical_value <- as.numeric(
        quantile(T_star_amax_values, probs = 1 - significance_level)
      )


      Dm_value <- max(c(
        (mean(sample_data[[h]]) - mean(sample_data[[1]])) /
          sqrt(
            var(sample_data[[h]]) / length(sample_data[[h]]) +
              var(sample_data[[1]]) / length(sample_data[[1]])
          ),

        (mean(sample_data[[h]]) - mean(sample_data[[num_datasets]])) /
          sqrt(
            var(sample_data[[h]]) / length(sample_data[[h]]) +
              var(sample_data[[num_datasets]]) /
              length(sample_data[[num_datasets]])
          )
      ))
    }

  }
  decision <- ifelse(Dm_value > critical_value,
                     "Reject null hypothesis",
                     "Do not reject null hypothesis")

  return(list(
    peak_type     = ifelse(peak_supplied, "Known", "Estimated"),
    peak_location = h,
    T2_test_statistic = Dm_value,
    critical_value = critical_value,
    decision = decision
  ))
}












